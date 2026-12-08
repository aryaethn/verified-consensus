module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeAnchorRows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalAssembly
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetNative
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalSourceCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWarmParent
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Quorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Acceptance
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFinalCoverage
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRetention
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # One native anchor pair

Ancestry and the anchor step between two consecutive final anchors, with the
equal-height rows supplied natively. The proposal-head passage, the high origin
above the earlier anchor, the earlier anchor's height and report acquisition
stay inputs. -/

public section

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- **A native anchor pair.** For a later honest anchor `X` whose proposal call
passes every earlier high origin (`hpass`) and an earlier anchor `B` below such
an origin (`hcover`), `B` is an honest ancestor of `X` and the step from `B` to
`X` holds. The equal-height rows are `final_anchor_rows_native_of_cover`; the
earlier anchor's height floor and report acquisition (`hrep`, by `c`, with the
cover time the proposal's slot start) stay inputs. -/
theorem final_anchor_pair_native (Q : FinalQueryAt S A V cfg M) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hdd : Healing.drainTime Q.params a + 4 * Q.params.Δ ≤ Q.deadline)
    (hpass : ∀ {p : Fin (Fintype.card V)} {i u : Nat},
      Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i) →
      Healing.drainTime Q.params a ≤ Q.params.ts u →
      ∀ {ell : ACLabel (goldilocksNode Q.params)}
        {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
          (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)},
      Q.trace.projAC.CallAt p i ell → ell.call = .proposal →
      (AC.acProposal Q.params (Q.trace.projAC.state p i) ell.frame
        (Q.trace.time i)).2 = some (d, pay) →
      Q.trace.time i = Q.params.ts u → Q.trace.time i ≤ Q.deadline →
      ∀ O, (∃ x r l, Healing.Growing.HighOrigin Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x r l O ∧
          Q.trace.time r < Q.params.ts u) →
        Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
          O d.head)
    {x : Nat} {p : Fin (Fintype.card V)} {kX q : Nat} {B X : Blk Q.params}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (ht : Q.trace.time (q + 1) = Q.params.ts x)
    (hq : Q.query < Q.trace.time (q + 1))
    (hcut : Q.params.ts x + Q.params.Δ ≤ Q.deadline)
    (hcover : ∃ z r l O, Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O ∧
      Q.trace.time r < Q.params.ts x ∧
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B O)
    (hhigh : ∀ y j t, 0 ≤ t → t ≤ Q.deadline → (∀ k < j, Q.trace.time k ≤ t) →
      Q.run.2.key y ∉ Q.run.2.faultyAt t → B ∈ (Q.trace.state y j).fg.tree →
      Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
        ((Q.trace.state y j).fg.σ B.root).h)
    {c : Time} (hgc : AC.gbar Q.gst ≤ c)
    (hcx : c + (Q.run.1.ΔFG + (A.releaseGap : Time) * Q.run.1.ΔAC) ≤ Q.params.ts x)
    (hrep :
      (∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts x) →
        ∃ r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
          Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
          R ∈ (Q.trace.state z r).fg.tree ∧
          Anc (Q.trace.HonestBlocksAt
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B R) ∨
      ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
        Q.run.2.key z ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
        R ∈ (Q.trace.state z r).fg.tree ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B R ∧
        ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h) :
    Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B X ∧
      Obligations.Growing.AnchorStepAt Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) B X := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  have hΔ := Q.params.toParams.hΔ
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have hcut' : Q.params.ts x ≤ Q.deadline := by linarith
  have hR : Healing.drainTime Q.params a ≤ Q.params.ts x :=
    (final_drain_before_query Q.toHealthyQueryAt ha).trans (ht ▸ hq.le)
  have hFC : Q.run.1.ΔFG + (A.releaseGap : Time) * Q.run.1.ΔAC > 0 := by
    have := Q.run.1.ΔFG_pos
    have : (0 : Time) ≤ (A.releaseGap : Time) * Q.run.1.ΔAC :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith [Q.run.1.ΔAC_pos])
    linarith
  have hgx : AC.gbar Q.gst ≤ Q.params.ts x := by linarith
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time (q + 1)) := by
    rw [ht]
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right hΔ.le) hf
  have h0 := hr.time_nonneg (q + 1)
  have hpb : Q.trace.time (q + 1) ≤ Q.deadline := ht ▸ hcut'
  have hpk1 : ∀ j < q + 1, Q.trace.time j ≤ Q.trace.time (q + 1) :=
    fun j hj => hr.time_mono hj.le
  have hpk2 : ∀ j < q + 1 + 1, Q.trace.time j ≤ Q.trace.time (q + 1) :=
    fun j hj => hr.time_mono (by omega)
  have hsrc := final_high_source_cover Q.toHealthyQueryAt ha hdd
  refine ⟨final_anc_of_duty_head Q hpX ho ht hcut' hR hpass hcover,
    final_anchor_step Q hpX ho ht hq hcut hR hpass hcover ?_⟩
  dsimp only
  intro Pr hPr2 hpar heq2
  obtain ⟨_, _, _, _, _, _, htime, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  obtain ⟨P, hP, hPr, hB, hBP⟩ := final_warm_parent_ancestry Q.toHealthyQueryAt hpX ho ht
    (fun ell d pay hc hcall hd => duty_head_of_cover Q hpX hcut' hR hpass hcover
      (hpX.designated ▸ hc) hcall (hpX.designated ▸ hd) (htime.trans ht)) Pr.root hpar
  have st1 : (Q.trace.state p (q + 1)).fg = ((Simulation.nativeTrace S policy Q.run.2
      Q.hn).state p (q + 1)).fg.toStore := by
    rw [projectedTrace_state, Simulation.project_eq]
  have hP1 : P ∈ (Q.trace.state p (q + 1)).fg.tree := by rw [st1]; exact hP
  have hB1 : B ∈ (Q.trace.state p (q + 1)).fg.tree := by rw [st1]; exact hB
  have hsub1 : (Q.trace.state p (q + 1)).fg.tree ⊆ Q.trace.HonestBlocksAt H :=
    fun W hW => ⟨p, q + 1, Q.trace.time (q + 1), h0, hpk1, hp, hW⟩
  have hsub2 : (Q.trace.state p (q + 1 + 1)).fg.tree ⊆ Q.trace.HonestBlocksAt H :=
    fun W hW => ⟨p, q + 1 + 1, Q.trace.time (q + 1), h0, hpk2, hp, hW⟩
  have hPeq : P = Pr := (Simulation.projectedTrace_honest_blocks_coherent S policy Q.run.2
    Q.hn Q.valid Q.noCollision).1 (hsub1 hP1) (hsub2 hPr2) hPr
  subst hPeq
  have hBP1 : (Q.trace.state p (q + 1)).fg.Anc B P := by rw [st1]; exact hBP
  have shP := G.shared_state p (q + 1) _ p (q + 1 + 1) _ h0 hpb hpk1 hp h0 hpb hpk2 hp
    P hP1 hPr2
  have shB := G.shared_state p (q + 1) _ p (q + 1 + 1) _ h0 hpb hpk1 hp h0 hpb hpk2 hp
    B hB1 (G.tree_mono p (q + 1 + 1) _ h0 hpb hpk2 hp (q + 1) (by omega) hB1)
  have heq : ((Q.trace.state p (q + 1)).fg.σ P.root).h =
      ((Q.trace.state p (q + 1)).fg.σ B.root).h := by
    rw [shP, shB]; exact heq2
  have hbud := final_step_live_budget Q.toHealthyQueryAt ho (by simpa only [hpX.slot] using ht)
    (by simpa only [hpX.slot, ← ht] using hp) (hcut'.trans Q.deadline_bounded) P.root hpar
  have hchain : ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p (q + 1)).fg.chainState
      P.root = ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p
        (q + 1 + 1)).fg.chainState P.root := by
    have hP2 : P ∈ ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p
        (q + 1 + 1)).fg.toStore.tree := by
      rw [projectedTrace_state, Simulation.project_eq] at hPr2; exact hPr2
    apply Simulation.chainState_eq_of_shared
      (Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn p (q + 1))
      (Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn p (q + 1 + 1)) ?_ hP hP2
    intro Y hY Z hZ hYZ
    have hY' : Y ∈ (Q.trace.state p (q + 1)).fg.tree := by rw [st1]; exact hY
    have hZ' : Z ∈ (Q.trace.state p (q + 1 + 1)).fg.tree := by
      rw [projectedTrace_state, Simulation.project_eq]; exact hZ
    exact (Simulation.projectedTrace_honest_blocks_coherent S policy Q.run.2
      Q.hn Q.valid Q.noCollision).1 (hsub1 hY') (hsub2 hZ') hYZ
  have hbudget : selectedBudget Q.run.2
      ((FGExecution.dynasty { Q.params.toParams.fg with
        registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy }).index
        (((Simulation.nativeTrace S (fun n => (cfg.policies M n).toFGPolicy)
          Q.run.2 Q.hn).state p (q + 1 + 1)).fg.chainState P.root)) (Q.params.ts x) := by
    rw [← hchain]
    exact (selectedQuorumFacts_liveBudget_iff S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget _ _).mp hbud
  rw [store_execution_stateAt]
  exact final_anchor_rows_native_of_cover Q.toHealthyQueryAt hsrc ha
    (final_isReset_in_quarantine Q.toHealthyQueryAt ha) (by linarith) hcut' hgx hR
    ((final_cutZ_le_query Q.toHealthyQueryAt).trans (ht ▸ hq.le)) (by linarith) hgc hcx
    le_rfl hpX ho ht hpar hB1 hBP1 heq (hhigh p (q + 1) _ h0 hpb hpk1 hp hB1) hbudget hrep

set_option backward.isDefEq.respectTransparency false in
/-- **A height floor across an anchor step.** A block `A` held at an honest
store cut no later than the deadline and two heights above the snapshot at
every honest store, with an anchor step to `X`, puts `X` two heights above the
snapshot at every honest store. -/
theorem final_floor_of_anchor_step (Q : FinalQueryAt S A V cfg M) {Ab X : Blk Q.params}
    (hs : Obligations.Growing.AnchorStepAt Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Ab X)
    {pA : Fin (Fintype.card V)} {k : Nat}
    (hAp : Ab ∈ (Q.trace.state pA (k + 1)).fg.tree)
    (hpa : Q.run.2.key pA ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hta : Q.trace.time k ≤ Q.deadline)
    (hhigh : ∀ y j t, 0 ≤ t → t ≤ Q.deadline → (∀ k < j, Q.trace.time k ≤ t) →
      Q.run.2.key y ∉ Q.run.2.faultyAt t → Ab ∈ (Q.trace.state y j).fg.tree →
      Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
        ((Q.trace.state y j).fg.σ Ab.root).h) :
    ∀ y j t, 0 ≤ t → t ≤ Q.deadline → (∀ k < j, Q.trace.time k ≤ t) →
      Q.run.2.key y ∉ Q.run.2.faultyAt t → X ∈ (Q.trace.state y j).fg.tree →
      Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
        ((Q.trace.state y j).fg.σ X.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  intro y j t ht0 htd hjt hy hX
  obtain ⟨z, j1, j2, hz1, hz2, hA, hX2, hstep⟩ := Obligations.Growing.anchorStepAt_iff.mp hs
  let b := max t (max (Q.trace.time j1) (max (Q.trace.time j2) Q.deadline))
  have G := heldStoreGeometry S policy Q.run.2 Q.hn b Q.valid Q.noCollision
  have hpre (k : Nat) : ∀ m < k, Q.trace.time m ≤ Q.trace.time k :=
    fun _ hm => hr.time_mono hm.le
  have shA := G.shared_state z j1 _ pA (k + 1) (Q.trace.time k) (hr.time_nonneg _)
    (le_max_of_le_right (le_max_left _ _)) (hpre j1) hz1 (hr.time_nonneg _)
    (hta.trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
    (fun m hm => hr.time_mono (by omega)) hpa _ hA hAp
  have shX := G.shared_state z j2 _ y j t (hr.time_nonneg _)
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) (hpre j2) hz2 ht0
    (le_max_left _ _) hjt hy _ hX2 hX
  have hA1 := hhigh _ _ _ (hr.time_nonneg _) hta (fun m hm => hr.time_mono (by omega)) hpa hAp
  have e1 : ((Q.trace.state z j1).fg.σ Ab.root).h =
      ((Q.trace.state pA (k + 1)).fg.σ Ab.root).h := congrArg FG.ChainState.h shA
  have e2 : ((Q.trace.state z j2).fg.σ X.root).h =
      ((Q.trace.state y j).fg.σ X.root).h := congrArg FG.ChainState.h shX
  change _ ≤ ((Q.trace.state y j).fg.σ X.root).h
  change _ ≤ ((Q.trace.state pA (k + 1)).fg.σ Ab.root).h at hA1
  omega

set_option backward.isDefEq.respectTransparency false in
/-- **The anchor chain from native anchor pairs.** For the run's reset, a
proposal-head passage `hpass`, four designated anchors with the facts of
`final_four_designated`, the first anchor two heights above the snapshot, and
per pair whose earlier anchor is two heights above it a high origin above that
anchor and a report cover with delivery slack, the anchors form the chain that
`final_progress_of_anchor_chain` reads. -/
theorem final_anchor_chain_of_anchors (Q : FinalQueryAt S A V cfg M) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hpass : ∀ {p : Fin (Fintype.card V)} {i u : Nat},
      Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i) →
      Healing.drainTime Q.params a ≤ Q.params.ts u →
      ∀ {ell : ACLabel (goldilocksNode Q.params)}
        {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
          (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)},
      Q.trace.projAC.CallAt p i ell → ell.call = .proposal →
      (AC.acProposal Q.params (Q.trace.projAC.state p i) ell.frame
        (Q.trace.time i)).2 = some (d, pay) →
      Q.trace.time i = Q.params.ts u → Q.trace.time i ≤ Q.deadline →
      ∀ O, (∃ x r l, Healing.Growing.HighOrigin Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x r l O ∧
          Q.trace.time r < Q.params.ts u) →
        Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
          O d.head)
    {start : Nat} {B : Fin 4 → Blk Q.params} {q : Fin 4 → Nat}
    (hd : ∀ a, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace (B a).proposer (q a) (q a + 1) (B a) ∧
      (B a).slot = start + a.val * A.finalSlots ∧ 0 < (B a).slot ∧
      Q.query < Q.trace.time (q a + 1) ∧
      Q.trace.time (q a + 1) + Q.params.Δ ≤ Q.deadline ∧
      Q.trace.time (q a + 1) = Q.params.toParams.slotTime (B a).slot ∧
      Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B a).proposer
        (Q.trace.time (q a + 1)) ∧
      Q.trace.AcceptAt (B a).proposer (q a + 1) (B a) ∧
      Generic.HonestProposal Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
        (B a).slot (B a).proposer (q a + 1) (B a))
    (h0 : ∀ y j t, 0 ≤ t → t ≤ Q.deadline → (∀ k < j, Q.trace.time k ≤ t) →
      Q.run.2.key y ∉ Q.run.2.faultyAt t → B 0 ∈ (Q.trace.state y j).fg.tree →
      Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
        ((Q.trace.state y j).fg.σ (B 0).root).h)
    (hsteps : ∀ i : Fin 3,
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
            ((Q.trace.state z r).fg.σ R.root).h)) :
    0 < (B 0).slot ∧ Q.trace.AcceptAt (B 3).proposer (q 3 + 1) (B 3) ∧
      Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B 3).proposer
        (Q.trace.time (q 3 + 1)) ∧
      Q.trace.time (q 3 + 1) + Q.params.Δ ≤ Q.deadline ∧
      (B 3).slot ≤ (B 0).slot + S.δt ∧
      Q.query ≤ Q.params.toParams.slotTime (B 0).slot ∧
      (∀ a : Fin 3, Anc (Q.trace.HonestBlocksAt
        (fun u => {z | Q.run.2.key z ∉ Q.run.2.faultyAt u})) (B a.castSucc) (B a.succ)) ∧
      ∀ a : Fin 3, Obligations.Growing.AnchorStepAt Q.trace
        (fun u => {z | Q.run.2.key z ∉ Q.run.2.faultyAt u}) (B a.castSucc) (B a.succ) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hts (x : Nat) : Q.params.toParams.slotTime x = Q.params.ts x := by
    rw [Q.params.slotTime_eq]; rfl
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have hΔ := Q.params.toParams.hΔ
  have hdd : Healing.drainTime Q.params a + 4 * Q.params.Δ ≤ Q.deadline := by
    obtain ⟨_, hs0, _, hq0, _, ht0, _⟩ := hd 0
    obtain ⟨_, hs1, _, _, hc1, ht1, _⟩ := hd 1
    have hdq := final_drain_before_query Q.toHealthyQueryAt ha
    have hfs : 0 < A.finalSlots := by
      have := A.two_le_fgSlots
      simp only [ContractAssumptions.finalSlots, ContractAssumptions.fgDelay]
      omega
    have hx : (B 0).slot + 1 ≤ (B 1).slot := by
      rw [hs0, hs1]; simp only [Fin.val_zero, Fin.val_one]; omega
    have h01 := (AC.ts_le_iff Q.params).mpr (show ((B 0).slot + 1 : Int) ≤ (B 1).slot by
      exact_mod_cast hx)
    rw [ht0, hts] at hq0
    rw [ht1, hts] at hc1
    simp only [AC.ACParams.ts] at h01 hq0 hc1 ⊢
    linarith
  have pair (i : Fin 3) (hhigh : ∀ y j t, 0 ≤ t → t ≤ Q.deadline → (∀ k < j, Q.trace.time k ≤ t) →
        Q.run.2.key y ∉ Q.run.2.faultyAt t → B i.castSucc ∈ (Q.trace.state y j).fg.tree →
        Healing.Growing.HZ Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
          ((Q.trace.state y j).fg.σ (B i.castSucc).root).h) :
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
          (B i.castSucc) (B i.succ) ∧
        Obligations.Growing.AnchorStepAt Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) (B i.castSucc) (B i.succ) := by
    obtain ⟨ho, _, _, hq, hc, ht, _, _, hp⟩ := hd i.succ
    obtain ⟨hcover, c, hgc, hcx, hrep⟩ := hsteps i hhigh
    exact final_anchor_pair_native Q ha hdd hpass hp ho (ht.trans (hts _)) hq
      (by rw [← hts, ← ht]; exact hc) hcover hhigh hgc hcx hrep
  -- an anchor is held by its proposer after its acceptance
  have held (b : Fin 4) : B b ∈ (Q.trace.state (B b).proposer (q b + 1 + 1)).fg.tree ∧
      Q.run.2.key (B b).proposer ∉ Q.run.2.faultyAt (Q.trace.time (q b + 1)) := by
    obtain ⟨ho, _, _, _, _, ht, _, hacc, hp⟩ := hd b
    refine ⟨?_, ?_⟩
    · rw [projectedTrace_state, Simulation.project_eq]
      exact Simulation.nativeTrace_accept_mem S policy Q.run.2 Q.hn
        ((projectedTrace_callAt S policy Q.run.2 Q.hn _ _ _).mp hacc)
    · rw [ht]
      intro hf
      apply hp.honest
      exact Q.run.2.faultyAt_mono (le_add_of_nonneg_right hΔ.le) hf
  -- heights propagate along a step to every honest store
  have lift (i : Fin 3) (hhigh : ∀ y j t, 0 ≤ t → t ≤ Q.deadline → (∀ k < j, Q.trace.time k ≤ t) →
        Q.run.2.key y ∉ Q.run.2.faultyAt t → B i.castSucc ∈ (Q.trace.state y j).fg.tree →
        Healing.Growing.HZ Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
          ((Q.trace.state y j).fg.σ (B i.castSucc).root).h) :=
    final_floor_of_anchor_step Q (pair i hhigh).2 (held i.castSucc).1 (held i.castSucc).2
      (by obtain ⟨_, _, _, _, hca, _, _, _, _⟩ := hd i.castSucc; linarith) hhigh
  have h1 := lift 0 h0
  have h2 := lift 1 h1
  have hh (i : Fin 3) : ∀ y j t, 0 ≤ t → t ≤ Q.deadline → (∀ k < j, Q.trace.time k ≤ t) →
        Q.run.2.key y ∉ Q.run.2.faultyAt t → B i.castSucc ∈ (Q.trace.state y j).fg.tree →
        Healing.Growing.HZ Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
          ((Q.trace.state y j).fg.σ (B i.castSucc).root).h := by
    rcases i with ⟨_ | _ | _ | n, hn⟩
    · exact h0
    · exact h1
    · exact h2
    · omega
  obtain ⟨_, hs0, hpos0, hq0, _, ht0, _, _, _⟩ := hd 0
  obtain ⟨_, hs3, _, _, hc3, _, hready3, hacc3, _⟩ := hd 3
  refine ⟨hpos0, hacc3, hready3, hc3, ?_, ?_, fun i => (pair i (hh i)).1,
    fun i => (pair i (hh i)).2⟩
  · rw [hs3, hs0]
    have := final_anchor_span (A := A) (S := S) (start := start)
    simp only [Fin.val_zero]
    omega
  · rw [← ht0]; exact hq0.le


set_option backward.isDefEq.respectTransparency false in
/-- **Final progress from native anchor pairs.** Four designated anchors with the
facts of `final_four_designated` give the final read once, for the run's reset,
every later proposal call passes the earlier high origins, the first anchor is
two heights above the snapshot, and each consecutive pair whose earlier anchor is
two heights above it has a high origin above that anchor and a report cover by
some `c` with delivery slack. These are the inputs of `final_anchor_pair_native`;
acquisition stays explicit. -/
theorem final_progress_of_native_anchors (C : Valset.Advertisement V) (K : DynamicContract S A)
    (inputs : DynamicPremises S A V cfg C K → ∀ M ∈ C.supports,
      ∀ Q : FinalQueryAt S A V cfg M, ∃ a, Healing.Growing.IsReset Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a ∧
      (∀ {p : Fin (Fintype.card V)} {i u : Nat},
        Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i) →
        Healing.drainTime Q.params a ≤ Q.params.ts u →
        ∀ {ell : ACLabel (goldilocksNode Q.params)}
          {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
            (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)},
        Q.trace.projAC.CallAt p i ell → ell.call = .proposal →
        (AC.acProposal Q.params (Q.trace.projAC.state p i) ell.frame
          (Q.trace.time i)).2 = some (d, pay) →
        Q.trace.time i = Q.params.ts u → Q.trace.time i ≤ Q.deadline →
        ∀ O, (∃ x r l, Healing.Growing.HighOrigin Q.trace
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x r l O ∧
            Q.trace.time r < Q.params.ts u) →
          Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
            O d.head) ∧
      ∃ (start : Nat) (B : Fin 4 → Blk Q.params) (q : Fin 4 → Nat),
      (∀ a, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
          Q.trace (B a).proposer (q a) (q a + 1) (B a) ∧
        (B a).slot = start + a.val * A.finalSlots ∧ 0 < (B a).slot ∧
        Q.query < Q.trace.time (q a + 1) ∧
        Q.trace.time (q a + 1) + Q.params.Δ ≤ Q.deadline ∧
        Q.trace.time (q a + 1) = Q.params.toParams.slotTime (B a).slot ∧
        Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B a).proposer
          (Q.trace.time (q a + 1)) ∧
        Q.trace.AcceptAt (B a).proposer (q a + 1) (B a) ∧
        Generic.HonestProposal Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
          (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
          (B a).slot (B a).proposer (q a + 1) (B a)) ∧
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
              ((Q.trace.state z r).fg.σ R.root).h)) :
    Dynasty.FinalProgress S A V cfg C K := by
  apply final_progress_of_anchor_chain (C := C) (K := K)
  intro Hd M hM Q
  obtain ⟨a, ha, hpass, start, B, q, hd, h0, hsteps⟩ := inputs Hd M hM Q
  exact ⟨B, q 3 + 1, final_anchor_chain_of_anchors Q ha hpass hd h0 hsteps⟩

end Consensus.Goldilocks.Dynasty.FinalProgress
end
