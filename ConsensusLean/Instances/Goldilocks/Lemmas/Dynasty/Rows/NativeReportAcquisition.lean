module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalPlateauHeight
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProposalPasses
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalLockReport
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportCandidate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.SelectedReport
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Joined
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalLaterReport
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRenewalSupply
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportCall
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportPlacement
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.CandidateRenewal
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalUpdateSelection
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRenewalKernel
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalPostDrain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalAnchorOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativePostDrainNext
public section

/-! # Native report acquisition from a recent fast lock

At an honest joined `toFG` cut, a recent fast lock on `X` reads as the live candidate
`viable_ancestor(Φ, X)`, the deepest ancestor of `X` that is at or below `Φ.F` or in the viable
tree. So the report extends a block `B ⪯ X` exactly when `B` is such a candidate: viability is
needed of `B`, not of `X`, and same-slot locks extending `X` play no role.

The cut obligation is that `Φ.F` is compatible with `X`, split into two cases:
* `Φ.F ⪯ X` (`X ∈ Φ.tree`): `B` a candidate of `viable_ancestor` (in the viable tree, or at or
  below `Φ.F`; the viable tree of an honest call is nonempty) gives
  `B ⪯ viable_ancestor(Φ, X) ⪯ R`;
* `X ⪯ Φ.F`: every report extends `Φ.F ⪰ X ⪰ B`, but the lock on `X` is not live in the frame,
  so the report needs some other live candidate at the cut. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- An AC `toFG` return at a projected call is a report of the run. -/
private theorem final_reportAt_of_toFGAt (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {j : Nat} {ell : ACLabel (goldilocksNode Q.params)}
    {R : Blk Q.params} (hR : AC.ToFGAt Q.trace.projAC y j ell R) :
    Generic.ReportAt Q.trace y j R := by
  refine ⟨ell, Compose.projAC_callAt.mp hR.1, hR.2.1, ?_⟩
  have h := hR.2.2
  rw [projectedTrace_projAC] at h
  rw [projectedTrace_ac_state]
  simpa only [Simulation.nativeACTrace_time_eq, ← projectedTrace_time] using h

set_option backward.isDefEq.respectTransparency false in
/-- **Native report acquisition.** At an honest joined `toFG` cut `(y, j)` holding a recent fast
lock on `X`, a block `B ⪯ X` lies below the cut's report when the finalized block of the reading
frame is compatible with `X`: either `X` is in the frame and `B` is a held candidate of
`viable_ancestor` (the disjunction `final_held_origin_viable` supplies), or `X` is at or below the
frame's finalized block and the cut has some live candidate. -/
theorem final_report_of_recent_fast_lock (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)}
    (hc : Q.trace.projAC.CallAt y j ell) (hcall : ell.call = .toFG)
    (hjoin : AC.joined Q.params (Q.trace.projAC.state y j) (Q.trace.time j))
    {l : AC.Lock} (hl : l ∈ (Q.trace.projAC.state y j).locks) (hf : l.fast = true)
    (hs : Q.params.slot (Q.trace.time j) ≤ l.slot + 2)
    {X B : Blk Q.params} (hXr : X.root = l.block)
    (hBX : Anc (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B X)
    (hcase : (X ∈ ell.frame.tree ∧ (B ∈ ell.frame.viableTree ell.frame.tree ∨
        Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B ell.frame.F)) ∨
      (Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) X ell.frame.F ∧
        (AC.toFGCandidates Q.params (Q.trace.projAC.state y j) ell.frame
          (Q.trace.time j)).Nonempty)) :
    ∃ R, Generic.ReportAt Q.trace y j R ∧ R ∈ (Q.trace.state y j).fg.tree ∧
      Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hr := hac.upTo (hac.localRun.time_nonneg j)
  have hc' := (Trace.upTo_callAt Q.trace.projAC).mpr ⟨le_rfl, hc⟩
  obtain ⟨hPhi, hPhiU⟩ := AC.frameIn_of_callAt hr.localRun hy hc'
  obtain ⟨R, hR, hBR⟩ : ∃ R, AC.ToFGAt Q.trace.projAC y j ell R ∧ Anc (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R := by
    rcases hcase with ⟨hX, hB⟩ | ⟨hXF, P, hPc⟩
    · obtain ⟨hAt, -⟩ := AC.viableAncestor_anc hPhi hX
      obtain ⟨-, hAc, hmax⟩ := Frame.isViableAncestor_iff.mp (AC.viableAncestor_spec hPhi hX)
      have hBA : Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B (ell.frame.viableAncestor X) := by
        rcases hB with hBv | hBF
        · exact (hmax B (ProtocolBlocks.Frame.anc_tree_of_anc_U hr.localRun.coherent hPhi hPhiU
            (Frame.viableTree_subset hBv) hBX hX)
            (Frame.ancestorCandidate_iff.mpr (Or.inr hBv))).mono hPhiU
        · exact hBF.trans ((hmax _ (hPhi.rooted.2 X hX)
            (Frame.ancestorCandidate_of_anc_finalized hPhi .refl)).mono hPhiU)
      obtain ⟨W, hW⟩ := final_call_viableTree_nonempty Q hy hc
      obtain ⟨-, -, W', hW't, hW', hWW'⟩ := Frame.mem_viableTree_iff.mp hW
      have hAv : ell.frame.viableAncestor X ∈ ell.frame.viableTree ell.frame.tree := by
        rcases Frame.ancestorCandidate_iff.mp hAc with hAF | hAv
        · exact Frame.mem_viableTree_iff.mpr ⟨hAt, hPhi.rooted.2 _ hAt, W', hW't, hW',
            hAF.trans ((hPhi.rooted.2 W (Frame.viableTree_subset hW)).trans hWW')⟩
        · exact hAv
      have hPc := Simulation.projectedTrace_candidate_of_recent_lock S policy Q.run.2 Q.hn
        Q.valid Q.noCollision hy hAv hl hX hXr rfl hf hs
      obtain ⟨R, hR, hAR⟩ := Healing.Growing.native_candidate_report hac hy hc hcall hjoin hPc
      exact ⟨R, hR, hBA.trans hAR⟩
    · obtain ⟨R, hR, hPR⟩ := Healing.Growing.native_candidate_report hac hy hc hcall hjoin hPc
      have hPt := Frame.viableTree_subset hPc.1
      exact ⟨R, hR, hBX.trans (hXF.trans (((hPhi.rooted.2 P hPt).mono hPhiU).trans hPR))⟩
  have hRy : R ∈ (Q.trace.state y j).fg.tree := by
    have hRframe := AC.toFG_mem_frame hR.2.2
    rw [Simulation.projectedTrace_call_frame S policy Q.run.2 Q.hn (Compose.projAC_callAt.mp hc),
      Node.frame_eq, Goldilocks.Store.toFrame_tree] at hRframe
    exact hRframe.1
  exact ⟨R, final_reportAt_of_toFGAt Q hR, hRy, hBR⟩

set_option backward.isDefEq.respectTransparency false in
/-- Time-scoped form (writes by `T`) of `final_report_of_recent_fast_lock_held`.
 `final_report_of_recent_fast_lock` in the case `Φ.F ⪯ X`, with the candidate status of `B`
from `final_held_origin_viable`: a held high target `B ⪯ X`, compatible with every bounded high
origin and healed member, lies below the report of a bounded cut whose frame holds `X`. -/
theorem final_report_of_recent_fast_lock_held_upTo (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)}
    (hc : Q.trace.projAC.CallAt y j ell) (hcall : ell.call = .toFG)
    (hjoin : AC.joined Q.params (Q.trace.projAC.state y j) (Q.trace.time j))
    (hjb : Q.trace.time j ≤ Q.deadline)
    {T : Time} (hjT : Q.trace.time j ≤ T)
    {l : AC.Lock} (hl : l ∈ (Q.trace.projAC.state y j).locks) (hf : l.fast = true)
    (hs : Q.params.slot (Q.trace.time j) ≤ l.slot + 2)
    {X B : Blk Q.params} (hXr : X.root = l.block)
    (hBX : Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B X)
    (hX : X ∈ ell.frame.tree) (hBt : B ∈ ell.frame.tree)
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ T → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s T →
      Compatible (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : B ∈ (Q.trace.state y j).fg.tree → Healing.Growing.HZ Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state y j).fg.σ B.root).h) :
    ∃ R, Generic.ReportAt Q.trace y j R ∧ R ∈ (Q.trace.state y j).fg.tree ∧
      Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R := by
  have hac := projectedTrace_acRun S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn
    Q.valid rfl Q.noCollision
  obtain ⟨-, hPhiU⟩ := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg j)).localRun hy
    ((Trace.upTo_callAt Q.trace.projAC).mpr ⟨le_rfl, hc⟩)
  exact final_report_of_recent_fast_lock Q hy hc hcall hjoin hl hf hs hXr hBX
    (Or.inl ⟨hX, (final_held_origin_viable_upTo Q hcover hy hc hjb hjT hO1 hO2 hhigh hBt).imp_right
      fun h => h.mono hPhiU⟩)

set_option backward.isDefEq.respectTransparency false in
/-- `final_report_of_recent_fast_lock` in the case `Φ.F ⪯ X`, with the candidate status of `B`
from `final_held_origin_viable`: a held high target `B ⪯ X`, compatible with every bounded high
origin and healed member, lies below the report of a bounded cut whose frame holds `X`. -/
theorem final_report_of_recent_fast_lock_held (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)}
    (hc : Q.trace.projAC.CallAt y j ell) (hcall : ell.call = .toFG)
    (hjoin : AC.joined Q.params (Q.trace.projAC.state y j) (Q.trace.time j))
    (hjb : Q.trace.time j ≤ Q.deadline)
    {l : AC.Lock} (hl : l ∈ (Q.trace.projAC.state y j).locks) (hf : l.fast = true)
    (hs : Q.params.slot (Q.trace.time j) ≤ l.slot + 2)
    {X B : Blk Q.params} (hXr : X.root = l.block)
    (hBX : Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B X)
    (hX : X ∈ ell.frame.tree) (hBt : B ∈ ell.frame.tree)
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ Q.deadline → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline →
      Compatible (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : B ∈ (Q.trace.state y j).fg.tree → Healing.Growing.HZ Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state y j).fg.σ B.root).h) :
    ∃ R, Generic.ReportAt Q.trace y j R ∧ R ∈ (Q.trace.state y j).fg.tree ∧
      Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R :=
  final_report_of_recent_fast_lock_held_upTo (T := Q.deadline) Q hcover hy hc hcall hjoin hjb hjb hl
      hf hs hXr hBX hX hBt hO1 hO2 hhigh

set_option backward.isDefEq.respectTransparency false in
/-- The reading frame of an honest `toFG` cut holds a block that the reader holds and that
extends the reader's finalized block. With `Kernel.Provenance.held_locks_on_chain`, which gives
every held lock a held block, this reduces `X ∈ Φ.tree` in `final_report_of_recent_fast_lock` to
`Φ.F ⪯ X`. -/
theorem final_toFG_frame_mem (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)} (hc : Q.trace.projAC.CallAt y j ell)
    {X : Blk Q.params} (hX : X ∈ (Q.trace.state y j).fg.tree)
    (hFX : Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
      (Q.trace.state y j).fg.F X) :
    X ∈ ell.frame.tree := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have sub : ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state y j).fg.toStore.tree ⊆
      Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) := by
    intro Z hZ
    refine ⟨y, j, Q.trace.time j,
      Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid j,
      fun q hq => Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid hq.le,
      hy, ?_⟩
    rw [projectedTrace_state, Simulation.project_eq]
    exact hZ
  have hX' := hX
  rw [projectedTrace_state, Simulation.project_eq] at hX' hFX
  have anc := store_lift_ancestry
    (Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn y j) sub
    (Simulation.projectedTrace_honest_blocks_root_injective S policy Q.run.2 Q.hn
      Q.valid Q.noCollision) hFX hX'
  rw [Simulation.projectedTrace_call_frame S policy Q.run.2 Q.hn (Compose.projAC_callAt.mp hc),
    Node.frame_eq, Goldilocks.Store.toFrame_tree]
  refine ⟨hX, ?_⟩
  rw [projectedTrace_state, Simulation.project_eq]
  exact anc

/-- **The report cover from per-node acquisition.** If every node honest at `d` either reports
above `B` by `c` (honest at its report, the report held) or some report by `c` of a node honest
at `max(c_z, t_r)` is held, above `B` and strictly higher than `B` in its store, then the report
cover of `final_seed_height_native` holds: every honest node reports above `B`, or such a
strictly higher report exists. -/
theorem final_report_cover_of_acquisition (Q : HealthyQueryAt S A V cfg M cap)
    {B : Blk Q.params} {c d : Time}
    (hrow : ∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      (∃ r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
        Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
        R ∈ (Q.trace.state z r).fg.tree ∧
          Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R) ∨
      ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
        Q.run.2.key z ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
        R ∈ (Q.trace.state z r).fg.tree ∧
          Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R ∧
        ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h) :
    (∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      ∃ r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
        Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
        R ∈ (Q.trace.state z r).fg.tree ∧
          Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R) ∨
    ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key z ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
      R ∈ (Q.trace.state z r).fg.tree ∧
        Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R ∧
      ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h := by
  by_cases hhigher : ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key z ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
      R ∈ (Q.trace.state z r).fg.tree ∧
        Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R ∧
      ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h
  · exact Or.inr hhigher
  · exact Or.inl fun z hz => (hrow z hz).resolve_right hhigher

set_option backward.isDefEq.respectTransparency false in
/-- An honest store holds every honest-block ancestor of a block it holds. -/
private theorem final_held_of_anc (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {B X : Blk Q.params} (hX : X ∈ (Q.trace.state y j).fg.tree)
    (hBX : Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B X) :
    B ∈ (Q.trace.state y j).fg.tree := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have sub : ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state y j).fg.toStore.tree ⊆
      Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) := by
    intro Z hZ
    refine ⟨y, j, Q.trace.time j,
      Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid j,
      fun q hq => Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid hq.le,
      hy, ?_⟩
    rw [projectedTrace_state, Simulation.project_eq]
    exact hZ
  rw [projectedTrace_state, Simulation.project_eq] at hX ⊢
  have anc := store_lift_ancestry
    (Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn y j) sub
    (Simulation.projectedTrace_honest_blocks_root_injective S policy Q.run.2 Q.hn
      Q.valid Q.noCollision) hBX hX
  by_cases he : B = X
  · exact he ▸ hX
  · exact (anc.mem he).1

set_option backward.isDefEq.respectTransparency false in
/-- Heights in an honest store are monotone along honest-block ancestry into a held block. -/
private theorem final_height_le_of_anc (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {B X : Blk Q.params} (hX : X ∈ (Q.trace.state y j).fg.tree)
    (hBX : Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B X) :
    ((Q.trace.state y j).fg.σ B.root).h ≤ ((Q.trace.state y j).fg.σ X.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have sub : ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state y j).fg.toStore.tree ⊆
      Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) := by
    intro Z hZ
    refine ⟨y, j, Q.trace.time j,
      Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid j,
      fun q hq => Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid hq.le,
      hy, ?_⟩
    rw [projectedTrace_state, Simulation.project_eq]
    exact hZ
  rw [projectedTrace_state, Simulation.project_eq] at hX ⊢
  exact store_ancestry_height (Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn y j)
    (store_lift_ancestry (Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn y j) sub
      (Simulation.projectedTrace_honest_blocks_root_injective S policy Q.run.2 Q.hn
        Q.valid Q.noCollision) hBX hX)

set_option backward.isDefEq.respectTransparency false in
/-- Time-scoped form (writes by `T`) of `final_report_row_of_finality_below`.
 **The per-node report row, finality branch.** At an honest joined `toFG` cut `(y, j)` by the
deadline, holding a recent fast lock on a held block `X` that extends the reader's finalized
block, a held-or-finalized high target `B ⪯ X`, compatible with every bounded high origin and
healed member, lies below the cut's held report. The finalized block is compared with `B`: below
it the report extends the finalized block, above it `final_held_origin_viable` makes `B` a
candidate. -/
theorem final_report_row_of_finality_below_upTo (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)}
    (hc : Q.trace.projAC.CallAt y j ell) (hcall : ell.call = .toFG)
    (hjoin : AC.joined Q.params (Q.trace.projAC.state y j) (Q.trace.time j))
    (hjb : Q.trace.time j ≤ Q.deadline)
    {T : Time} (hjT : Q.trace.time j ≤ T)
    {l : AC.Lock} (hl : l ∈ (Q.trace.projAC.state y j).locks) (hf : l.fast = true)
    (hs : Q.params.slot (Q.trace.time j) ≤ l.slot + 2)
    {X B : Blk Q.params} (hXr : X.root = l.block)
    (hXy : X ∈ (Q.trace.state y j).fg.tree)
    (hFX : Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
      (Q.trace.state y j).fg.F X)
    (hBX : Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B X)
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ T → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s T →
      Compatible (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : B ∈ (Q.trace.state y j).fg.tree → Healing.Growing.HZ Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state y j).fg.σ B.root).h) :
    ∃ R, Generic.ReportAt Q.trace y j R ∧ R ∈ (Q.trace.state y j).fg.tree ∧
      Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R := by
  have hX := final_toFG_frame_mem Q hy hc hXy hFX
  have hF : ell.frame.F = (Q.trace.state y j).fg.F := by
    rw [Simulation.projectedTrace_call_frame S _ Q.run.2 Q.hn (Compose.projAC_callAt.mp hc),
      Node.frame_eq]
    rfl
  rcases Anc.total (Simulation.projectedTrace_honest_blocks_coherent S _ Q.run.2 Q.hn Q.valid
      Q.noCollision) hFX hBX with hFB | hBF
  · exact final_report_of_recent_fast_lock_held_upTo Q hcover hy hc hcall hjoin hjb hjT hl hf hs
      hXr hBX hX (final_toFG_frame_mem Q hy hc (final_held_of_anc Q hy hXy hBX) hFB) hO1 hO2 hhigh
  · exact final_report_of_recent_fast_lock Q hy hc hcall hjoin hl hf hs hXr hBX
      (Or.inl ⟨hX, Or.inr (hF ▸ hBF)⟩)

set_option backward.isDefEq.respectTransparency false in
/-- **The per-node report row, finality branch.** At an honest joined `toFG` cut `(y, j)` by the
deadline, holding a recent fast lock on a held block `X` that extends the reader's finalized
block, a held-or-finalized high target `B ⪯ X`, compatible with every bounded high origin and
healed member, lies below the cut's held report. The finalized block is compared with `B`: below
it the report extends the finalized block, above it `final_held_origin_viable` makes `B` a
candidate. -/
theorem final_report_row_of_finality_below (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)}
    (hc : Q.trace.projAC.CallAt y j ell) (hcall : ell.call = .toFG)
    (hjoin : AC.joined Q.params (Q.trace.projAC.state y j) (Q.trace.time j))
    (hjb : Q.trace.time j ≤ Q.deadline)
    {l : AC.Lock} (hl : l ∈ (Q.trace.projAC.state y j).locks) (hf : l.fast = true)
    (hs : Q.params.slot (Q.trace.time j) ≤ l.slot + 2)
    {X B : Blk Q.params} (hXr : X.root = l.block)
    (hXy : X ∈ (Q.trace.state y j).fg.tree)
    (hFX : Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
      (Q.trace.state y j).fg.F X)
    (hBX : Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B X)
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ Q.deadline → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline →
      Compatible (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : B ∈ (Q.trace.state y j).fg.tree → Healing.Growing.HZ Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state y j).fg.σ B.root).h) :
    ∃ R, Generic.ReportAt Q.trace y j R ∧ R ∈ (Q.trace.state y j).fg.tree ∧
      Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R :=
  final_report_row_of_finality_below_upTo (T := Q.deadline) Q hcover hy hc hcall hjoin hjb hjb hl hf
      hs hXr hXy hFX hBX hO1 hO2 hhigh

set_option backward.isDefEq.respectTransparency false in
/-- Time-scoped form (writes by `T`) of `final_report_row`.
 **The per-node report row.** At an honest joined `toFG` cut `(y, j)` by `c` and the deadline,
holding a recent fast lock on a held high origin `X` written by the cut, a high target `B ⪯ X`
(compatible with every bounded high origin and healed member) lies below the cut's held report,
or some earlier held report by `c`, of a node honest at `max(c_z, t_r)`, is above `B` and
strictly higher than `B` in its store. The split is
`final_finality_below_origin_or_higher_report` at the cut: finality below `X` gives the reader's
report (`final_report_row_of_finality_below`); the earlier report above `X` is strictly higher
than `X`, hence than `B`. This row is the input of `final_report_cover_of_acquisition` and of the
anchor rows' report premise. -/
theorem final_report_row_upTo (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {c : Time} {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)}
    (hc : Q.trace.projAC.CallAt y j ell) (hcall : ell.call = .toFG)
    (hjoin : AC.joined Q.params (Q.trace.projAC.state y j) (Q.trace.time j))
    (hjb : Q.trace.time j ≤ Q.deadline)
    {T : Time} (hjT : Q.trace.time j ≤ T) (hjc : Q.trace.time j ≤ c)
    {l : AC.Lock} (hl : l ∈ (Q.trace.projAC.state y j).locks) (hf : l.fast = true)
    (hs : Q.params.slot (Q.trace.time j) ≤ l.slot + 2)
    {X B : Blk Q.params} (hXr : X.root = l.block)
    (hXy : X ∈ (Q.trace.state y j).fg.tree)
    {x : Fin (Fintype.card V)} {r m : Nat}
    (ho : Healing.Growing.HighOrigin Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst x r m X)
    (hrj : Q.trace.time r ≤ Q.trace.time j)
    (hBX : Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B X)
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ T → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s T →
      Compatible (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : B ∈ (Q.trace.state y j).fg.tree → Healing.Growing.HZ Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state y j).fg.σ B.root).h) :
    (∃ r R, Generic.ReportAt Q.trace y r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
      R ∈ (Q.trace.state y r).fg.tree ∧
        Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R) ∨
    ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key z ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
      R ∈ (Q.trace.state z r).fg.tree ∧
        Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R ∧
      ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h := by
  rcases final_finality_below_origin_or_higher_report Q hcover hy hjb ho hrj with
    hFX | ⟨z, r', e, C, hz, hr'j, hC, hCz, hXC, hlt⟩
  · obtain ⟨R, hR, hRy, hBR⟩ := final_report_row_of_finality_below_upTo Q hcover hy hc hcall hjoin
      hjb hjT hl hf hs hXr hXy hFX hBX hO1 hO2 hhigh
    exact Or.inl ⟨j, R, hR, hjc, hy, hRy, hBR⟩
  · have hz' : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r') :=
      fun h => hz (Q.run.2.faultyAt_mono (le_max_right _ _) h)
    have hXz := final_held_of_anc Q hz' hCz hXC
    have hr'c : Q.trace.time r' ≤ c := (Simulation.projectedTrace_time_mono S _ Q.run.2 Q.hn
      Q.valid hr'j.le).trans hjc
    exact Or.inr ⟨z, r', C, final_reportAt_of_toFGAt Q hC, hr'c, hz, hCz, hBX.trans hXC,
      (final_height_le_of_anc Q hz' hXz hBX).trans_lt hlt⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The per-node report row.** At an honest joined `toFG` cut `(y, j)` by `c` and the deadline,
holding a recent fast lock on a held high origin `X` written by the cut, a high target `B ⪯ X`
(compatible with every bounded high origin and healed member) lies below the cut's held report,
or some earlier held report by `c`, of a node honest at `max(c_z, t_r)`, is above `B` and
strictly higher than `B` in its store. The split is
`final_finality_below_origin_or_higher_report` at the cut: finality below `X` gives the reader's
report (`final_report_row_of_finality_below`); the earlier report above `X` is strictly higher
than `X`, hence than `B`. This row is the input of `final_report_cover_of_acquisition` and of the
anchor rows' report premise. -/
theorem final_report_row (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {c : Time} {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)}
    (hc : Q.trace.projAC.CallAt y j ell) (hcall : ell.call = .toFG)
    (hjoin : AC.joined Q.params (Q.trace.projAC.state y j) (Q.trace.time j))
    (hjb : Q.trace.time j ≤ Q.deadline) (hjc : Q.trace.time j ≤ c)
    {l : AC.Lock} (hl : l ∈ (Q.trace.projAC.state y j).locks) (hf : l.fast = true)
    (hs : Q.params.slot (Q.trace.time j) ≤ l.slot + 2)
    {X B : Blk Q.params} (hXr : X.root = l.block)
    (hXy : X ∈ (Q.trace.state y j).fg.tree)
    {x : Fin (Fintype.card V)} {r m : Nat}
    (ho : Healing.Growing.HighOrigin Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst x r m X)
    (hrj : Q.trace.time r ≤ Q.trace.time j)
    (hBX : Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B X)
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ Q.deadline → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline →
      Compatible (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : B ∈ (Q.trace.state y j).fg.tree → Healing.Growing.HZ Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state y j).fg.σ B.root).h) :
    (∃ r R, Generic.ReportAt Q.trace y r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
      R ∈ (Q.trace.state y r).fg.tree ∧
        Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R) ∨
    ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key z ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
      R ∈ (Q.trace.state z r).fg.tree ∧
        Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R ∧
      ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h :=
  final_report_row_upTo (T := Q.deadline) Q hcover hy hc hcall hjoin hjb hjb hjc hl hf hs hXr hXy ho
      hrj hBX hO1 hO2 hhigh

set_option backward.isDefEq.respectTransparency false in
/-- Time-scoped form (writes by `T`) of `final_report_row_of_fast_update`.
 **The per-node report row from a fast update.** Let `y` make a fast update of slot `r` at
`j` on `D ⪰ B` and report at an honest joined `toFG` cut `i > j` by `c` and the deadline, with
`slot(t_i) ≤ r + 2`, the slot-`r + 1` committee honest-majority at `t_i`, and every honest
slot-`r + 1` vote by `t_i` extending `B` (`hext`: for `r = u` the next-slot extension of the
post-drain update, `final_post_drain_next_votes_extend`; for a later renewal `r > u` the renewal
extension, still an explicit input). If at every cut `q ∈ [j, i]` the finalized block is below
`B` or some earlier strictly higher report above `B` exists (`hfin`, supplied by
`final_finality_below_or_higher_report_of_origin_anc` with `Z = B`), then `y` reports above `B`
by `c`, or such a strictly higher report exists by `c`. The finalized block below `B` at every cut
keeps `B` in each frame, viable by `final_held_viable_descendant`, so the fast lock stays above
`B` (`native_floor_of_fast_update`). -/
theorem final_report_row_of_fast_update_upTo (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {c : Time} {y : Fin (Fintype.card V)} {j i r : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i)) (hji : j < i)
    {B D : Blk Q.params} {CV}
    (hfu : AC.FastUpdateAt Q.trace.projAC y j r D CV)
    (hBD : Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D)
    (hslot : Q.params.slot (Q.trace.time i) ≤ r + 2)
    (hf : 2 * ((voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2).committee (r + 1) ∩
      {z | Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time i)}ᶜ).ncard <
      Q.params.committeeSize)
    (hext : ∀ x q e, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time q) →
      AC.VoteAt Q.trace.projAC x q e → Q.trace.time q ≤ Q.trace.time i →
      e.msg.slot = r + 1 → AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg B)
    {ell : ACLabel (goldilocksNode Q.params)}
    (hc : Q.trace.projAC.CallAt y i ell) (hcall : ell.call = .toFG)
    (hjoin : AC.joined Q.params (Q.trace.projAC.state y i) (Q.trace.time i))
    (hib : Q.trace.time i ≤ Q.deadline)
    {T : Time} (hiT : Q.trace.time i ≤ T) (hic : Q.trace.time i ≤ c)
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ T → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s T →
      Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : ∀ q, j ≤ q → q ≤ i → B ∈ (Q.trace.state y q).fg.tree →
      Healing.Growing.HZ Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state y q).fg.σ B.root).h)
    (hfin : ∀ q, j ≤ q → q ≤ i →
      Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) (Q.trace.state y q).fg.F B ∨
      ∃ z r' e C, Q.run.2.key z ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r')) ∧ r' < q ∧
        AC.ToFGAt Q.trace.projAC z r' e C ∧ C ∈ (Q.trace.state z r').fg.tree ∧
        Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B C ∧
        ((Q.trace.state z r').fg.σ B.root).h < ((Q.trace.state z r').fg.σ C.root).h) :
    (∃ r R, Generic.ReportAt Q.trace y r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
      R ∈ (Q.trace.state y r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R) ∨
    ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key z ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
      R ∈ (Q.trace.state z r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R ∧
      ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hm := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid
  have h0 := Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid
  have hbh := Q.deadline_bounded
  have hyq : ∀ q, q ≤ i → Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time q) :=
    fun q hq hf' => hy (Q.run.2.faultyAt_mono (hm hq) hf')
  by_cases hall : ∀ q, j ≤ q → q ≤ i → Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) (Q.trace.state y q).fg.F B
  swap
  · push Not at hall
    obtain ⟨q, hjq, hqi, hnot⟩ := hall
    obtain ⟨z, r', e, C, hz, hr'q, hC, hCz, hBC, hlt⟩ := (hfin q hjq hqi).resolve_left hnot
    exact Or.inr ⟨z, r', C, final_reportAt_of_toFGAt Q hC,
      ((hm (hr'q.trans_le hqi).le).trans hic), hz, hCz, hBC, hlt⟩
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac.localRun.coherent
  have G : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have hgeo : ∀ q, q ≤ i → 0 ≤ Q.trace.time q ∧ Q.trace.time q ≤ Q.run.2.horizon ∧
      (∀ k < q, Q.trace.time k ≤ Q.trace.time q) :=
    fun q hq => ⟨h0 q, (hm hq).trans (hib.trans hbh), fun k hk => hm hk.le⟩
  -- `B` is held from the update on
  obtain ⟨ellj, Cj, hu, -, hDsel, -⟩ := id hfu
  have hDj : D ∈ (Q.trace.state y j).fg.tree := by
    have hr := hac.localRun.upTo (hac.localRun.time_nonneg j)
    have hPhi := AC.frameIn_of_callAt hr (hyq j hji.le)
      ((Trace.upTo_callAt _).mpr ⟨le_rfl, hu.1⟩)
    have hDt := (AC.deepest_mem hDsel).1.1.1
    rw [Simulation.projectedTrace_call_frame S policy Q.run.2 Q.hn
      (Compose.projAC_callAt.mp hu.1), Node.frame_eq, Goldilocks.Store.toFrame_tree] at hDt
    exact hDt.1
  have hBj := final_held_of_anc Q (hyq j hji.le) hDj hBD
  -- at every cut of the interval, `B` is in the frame and its own viable ancestor
  have hvt : ∀ q, j ≤ q → q ≤ i → FrameOK (Q.trace.state y q).fg.toFrame ∧
      B ∈ (Q.trace.state y q).fg.toFrame.viableTree (Q.trace.state y q).fg.toFrame.tree := by
    intro q hjq hqi
    obtain ⟨hq0, hqh, hqle⟩ := hgeo q hqi
    have hBq : B ∈ (Q.trace.state y q).fg.tree :=
      G.tree_mono y q _ hq0 hqh hqle (hyq q hqi) j hjq hBj
    have hsub : (Q.trace.state y q).fg.tree ⊆
        Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) :=
      fun _ h => ⟨y, q, Q.trace.time q, hq0, hqle, hyq q hqi, h⟩
    have hFB := G.lift_anc y q _ hq0 hqh hqle (hyq q hqi) _ B (hall q hjq hqi) hBq
    have hBt : B ∈ (Q.trace.state y q).fg.toFrame.tree := by
      rw [Goldilocks.Store.toFrame_tree]; exact ⟨hBq, hFB⟩
    have hPhi : FrameOK (Q.trace.state y q).fg.toFrame := by
      have := G.frameOK y q _ hq0 hqh hqle (hyq q hqi)
      rwa [Node.frame_eq] at this
    have hPhiU : (Q.trace.state y q).fg.toFrame.tree ⊆
        Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) :=
      fun Z hZ => hsub (by rw [Goldilocks.Store.toFrame_tree] at hZ; exact hZ.1)
    obtain ⟨W, hW, hBW, hvW⟩ := final_held_viable_descendant_upTo Q hcover (hyq q hqi)
      ((hm hqi).trans hib) ((hm hqi).trans hiT) hO1 hO2 (hhigh q hjq hqi) hBq
    have hWt : W ∈ (Q.trace.state y q).fg.toFrame.tree := by
      rw [Goldilocks.Store.toFrame_tree]; exact ⟨hW, hFB.trans hBW⟩
    refine ⟨hPhi, Frame.mem_viableTree_iff.mpr
      ⟨hBt, ?_, W, hWt, ⟨hW, hFB.trans hBW, hvW⟩,
        ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi hPhiU hBt (hBW.mono hsub) hWt⟩⟩
    exact ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi hPhiU hPhi.rooted.1
      ((hall q hjq hqi)) hBt
  have hframe : ∀ q, j ≤ q → q ≤ i →
      B ∈ (Q.trace.state y q).fg.toFrame.tree ∧
        (Q.trace.state y q).fg.toFrame.viableAncestor B = B := fun q hjq hqi =>
    ⟨Frame.viableTree_subset (hvt q hjq hqi).2, AC.viableAncestor_self (hvt q hjq hqi).1
      (Frame.viableTree_subset (hvt q hjq hqi).2) (Or.inl (hvt q hjq hqi).2)⟩
  obtain ⟨l, hl, hls, hlf, -, X, hX, hXr, hBX⟩ :=
    Simulation.native_floor_of_fast_update S policy Q.run.2 Q.hn Q.valid Q.noCollision hy hji
      hfu hBD hframe hslot hf hext
  have hfr : ell.frame = (Q.trace.state y i).fg.toFrame := by
    rw [Simulation.projectedTrace_call_frame S policy Q.run.2 Q.hn
      (Compose.projAC_callAt.mp hc), Node.frame_eq]
  have hl' : l ∈ (Q.trace.projAC.state y i).locks := by
    rw [projectedTrace_projAC, ← projectedTrace_ac_state]
    exact hl
  obtain ⟨R, hR, hRy, hBR⟩ := final_report_of_recent_fast_lock Q hy hc hcall hjoin hl' hlf
    (hls ▸ hslot) hXr
    (hBX.mono fun Z hZ => (hgeo i le_rfl).elim fun hi0 hh => by
      rw [Goldilocks.Store.toFrame_tree] at hZ
      exact ⟨y, i, Q.trace.time i, hi0, hh.2, hy, hZ.1⟩)
    (Or.inl ⟨hfr ▸ hX, Or.inl (hfr ▸ (hvt i hji.le le_rfl).2)⟩)
  exact Or.inl ⟨i, R, hR, hic, hy, hRy, hBR⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The per-node report row from a fast update.** Let `y` make a fast update of slot `r` at
`j` on `D ⪰ B` and report at an honest joined `toFG` cut `i > j` by `c` and the deadline, with
`slot(t_i) ≤ r + 2`, the slot-`r + 1` committee honest-majority at `t_i`, and every honest
slot-`r + 1` vote by `t_i` extending `B` (`hext`: for `r = u` the next-slot extension of the
post-drain update, `final_post_drain_next_votes_extend`; for a later renewal `r > u` the renewal
extension, still an explicit input). If at every cut `q ∈ [j, i]` the finalized block is below
`B` or some earlier strictly higher report above `B` exists (`hfin`, supplied by
`final_finality_below_or_higher_report_of_origin_anc` with `Z = B`), then `y` reports above `B`
by `c`, or such a strictly higher report exists by `c`. The finalized block below `B` at every cut
keeps `B` in each frame, viable by `final_held_viable_descendant`, so the fast lock stays above
`B` (`native_floor_of_fast_update`). -/
theorem final_report_row_of_fast_update (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {c : Time} {y : Fin (Fintype.card V)} {j i r : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i)) (hji : j < i)
    {B D : Blk Q.params} {CV}
    (hfu : AC.FastUpdateAt Q.trace.projAC y j r D CV)
    (hBD : Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D)
    (hslot : Q.params.slot (Q.trace.time i) ≤ r + 2)
    (hf : 2 * ((voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2).committee (r + 1) ∩
      {z | Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time i)}ᶜ).ncard <
      Q.params.committeeSize)
    (hext : ∀ x q e, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time q) →
      AC.VoteAt Q.trace.projAC x q e → Q.trace.time q ≤ Q.trace.time i →
      e.msg.slot = r + 1 → AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg B)
    {ell : ACLabel (goldilocksNode Q.params)}
    (hc : Q.trace.projAC.CallAt y i ell) (hcall : ell.call = .toFG)
    (hjoin : AC.joined Q.params (Q.trace.projAC.state y i) (Q.trace.time i))
    (hib : Q.trace.time i ≤ Q.deadline) (hic : Q.trace.time i ≤ c)
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ Q.deadline → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline →
      Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : ∀ q, j ≤ q → q ≤ i → B ∈ (Q.trace.state y q).fg.tree →
      Healing.Growing.HZ Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state y q).fg.σ B.root).h)
    (hfin : ∀ q, j ≤ q → q ≤ i →
      Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) (Q.trace.state y q).fg.F B ∨
      ∃ z r' e C, Q.run.2.key z ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r')) ∧ r' < q ∧
        AC.ToFGAt Q.trace.projAC z r' e C ∧ C ∈ (Q.trace.state z r').fg.tree ∧
        Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B C ∧
        ((Q.trace.state z r').fg.σ B.root).h < ((Q.trace.state z r').fg.σ C.root).h) :
    (∃ r R, Generic.ReportAt Q.trace y r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
      R ∈ (Q.trace.state y r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R) ∨
    ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key z ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
      R ∈ (Q.trace.state z r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R ∧
      ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h :=
  final_report_row_of_fast_update_upTo (T := Q.deadline) Q hcover hy hji hfu hBD hslot hf hext hc
      hcall hjoin hib hib hic hO1 hO2 hhigh hfin

set_option backward.isDefEq.respectTransparency false in
/-- An honest update is joined in the run's restart sense at its own time. -/
private theorem final_joinedAt_of_update (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {j r : Nat} {ell : ACLabel (goldilocksNode Q.params)}
    (hu : AC.UpdateAt Q.trace.projAC y j r ell) :
    Q.trace.JoinedAt y (Q.trace.time j) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hc : (Simulation.nativeACTrace S policy Q.run.2 Q.hn).CallAt y j ell := by
    have h := hu.1
    rwa [projectedTrace_projAC] at h
  rw [projectedTrace_joined_iff S policy Q.run.2 Q.hn Q.valid]
  have ht : (Simulation.nativeACTrace S policy Q.run.2 Q.hn).time j = Q.trace.time j := by
    rw [Simulation.nativeACTrace_time_eq, projectedTrace_time]
  rw [← ht, nativeACTrace_joined_state S policy Q.run.2 Q.hn Q.valid hc]
  · have h : AC.joined Q.params (Q.trace.projAC.state y j) (Q.trace.time j) := hu.2.2.2
    rw [projectedTrace_projAC] at h
    rw [ht]
    exact h
  · rintro ⟨l, hl, hrs⟩
    have heq : l = ell := Option.some.inj (hl.2.symm.trans hc.2)
    rw [heq, hu.2.1] at hrs
    cases hrs

set_option backward.isDefEq.respectTransparency false in
/-- Time-scoped form (writes by `T`) of `final_report_row_of_fast_update_origin`.
 **The per-node report row from a fast update, with the finality split.**
`final_report_row_of_fast_update` with its per-cut finality premise discharged by
`final_finality_below_or_higher_report_of_origin_anc` (`Z = B`) at the high origin that the fast
update itself writes: the update's lock block `O = viable_ancestor(Φ_j, D)`, above `B` because `B`
is viable at the update, and high because `B` is. Requires the update after `c_z`. -/
theorem final_report_row_of_fast_update_origin_upTo (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {c : Time} {y : Fin (Fintype.card V)} {j i r : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i)) (hji : j < i)
    (hzj : Healing.cutZ Q.params.toParams Q.gst ≤ Q.trace.time j)
    {B D : Blk Q.params} {CV}
    (hfu : AC.FastUpdateAt Q.trace.projAC y j r D CV)
    (hBD : Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D)
    (hslot : Q.params.slot (Q.trace.time i) ≤ r + 2)
    (hf : 2 * ((voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2).committee (r + 1) ∩
      {z | Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time i)}ᶜ).ncard <
      Q.params.committeeSize)
    (hext : ∀ x q e, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time q) →
      AC.VoteAt Q.trace.projAC x q e → Q.trace.time q ≤ Q.trace.time i →
      e.msg.slot = r + 1 → AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg B)
    {ell : ACLabel (goldilocksNode Q.params)}
    (hc : Q.trace.projAC.CallAt y i ell) (hcall : ell.call = .toFG)
    (hjoin : AC.joined Q.params (Q.trace.projAC.state y i) (Q.trace.time i))
    (hib : Q.trace.time i ≤ Q.deadline)
    {T : Time} (hiT : Q.trace.time i ≤ T) (hic : Q.trace.time i ≤ c)
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ T → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s T →
      Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : ∀ q, j ≤ q → q ≤ i → B ∈ (Q.trace.state y q).fg.tree →
      Healing.Growing.HZ Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state y q).fg.σ B.root).h) :
    (∃ r R, Generic.ReportAt Q.trace y r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
      R ∈ (Q.trace.state y r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R) ∨
    ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key z ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
      R ∈ (Q.trace.state z r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R ∧
      ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hm := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid
  have hbh := Q.deadline_bounded
  have hyj : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) :=
    fun hf' => hy (Q.run.2.faultyAt_mono (hm hji.le) hf')
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨ellj, Cj, hu, hconf, hDsel, hCV⟩ := id hfu
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg j)
  obtain ⟨hPhi, hPhiU⟩ := AC.frameIn_of_callAt hr hyj ((Trace.upTo_callAt _).mpr ⟨le_rfl, hu.1⟩)
  have hfr : ellj.frame = (Q.trace.state y j).fg.toFrame := by
    rw [Simulation.projectedTrace_call_frame S policy Q.run.2 Q.hn
      (Compose.projAC_callAt.mp hu.1), Node.frame_eq]
  have hDt := (AC.deepest_mem hDsel).1.1.1
  have hDj : D ∈ (Q.trace.state y j).fg.tree := by
    have h := hDt
    rw [hfr, Goldilocks.Store.toFrame_tree] at h
    exact h.1
  have hBj := final_held_of_anc Q hyj hDj hBD
  -- the written lock block
  have hOt := (AC.viableAncestor_anc hPhi hDt).1
  have hOj : ellj.frame.viableAncestor D ∈ (Q.trace.state y j).fg.tree := by
    have h := hOt
    rw [hfr, Goldilocks.Store.toFrame_tree] at h
    rw [hfr]
    exact h.1
  have hU := hac.localRun.coherent
  -- `B` lies below the written block: compare it with the finalized block, a candidate below `D`
  have hFD : Anc (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) ellj.frame.F D :=
    (hPhi.rooted.2 D hDt).mono hPhiU
  have hBO : Anc (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B (ellj.frame.viableAncestor D) := by
    have hFO := AC.anc_viableAncestor_of_ancestorCandidate hPhi
      (Frame.ancestorCandidate_of_anc_finalized hPhi .refl) hDt (hPhi.rooted.2 D hDt)
    rcases Anc.total hU hFD hBD with hFB | hBF
    · have hFB' : Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) (Q.trace.state y j).fg.F B := by
        have h := hFB
        rw [hfr] at h
        exact h
      have hBt : B ∈ ellj.frame.tree := final_toFG_frame_mem Q hyj hu.1 hBj hFB'
      have hcand := final_held_origin_viable_upTo Q hcover hyj hu.1 ((hm hji.le).trans hib)
        ((hm hji.le).trans hiT) hO1 hO2
        (hhigh j le_rfl hji.le) hBt
      exact (AC.anc_viableAncestor_of_ancestorCandidate hPhi
        (Frame.ancestorCandidate_iff.mpr hcand.symm) hDt
        (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi hPhiU hBt hBD hDt)).mono hPhiU
    · exact hBF.trans (hFO.mono hPhiU)
  have hhighO : Healing.Growing.HZ Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state y j).fg.σ (ellj.frame.viableAncestor D).root).h :=
    (hhigh j le_rfl hji.le hBj).trans (final_height_le_of_anc Q hyj hOj hBO)
  have ho : Healing.Growing.HighOrigin Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst y j r
      (ellj.frame.viableAncestor D) := by
    refine ⟨?_, final_joinedAt_of_update Q hu, ⟨CV, ellj, D, hu.1, Or.inl hfu, rfl⟩, hhighO⟩
    change Q.run.2.key y ∉ Q.run.2.faultyAt _
    rwa [max_eq_right hzj]
  exact final_report_row_of_fast_update_upTo Q hcover hy hji hfu hBD hslot hf hext hc hcall hjoin
    hib
    hiT hic hO1 hO2 hhigh fun q hjq hqi =>
      final_finality_below_or_higher_report_of_origin_anc Q hcover
        (fun hf' => hy (Q.run.2.faultyAt_mono (hm hqi) hf')) ((hm hqi).trans hib) ho
        (hm hjq) hBO

set_option backward.isDefEq.respectTransparency false in
/-- **The per-node report row from a fast update, with the finality split.**
`final_report_row_of_fast_update` with its per-cut finality premise discharged by
`final_finality_below_or_higher_report_of_origin_anc` (`Z = B`) at the high origin that the fast
update itself writes: the update's lock block `O = viable_ancestor(Φ_j, D)`, above `B` because `B`
is viable at the update, and high because `B` is. Requires the update after `c_z`. -/
theorem final_report_row_of_fast_update_origin (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {c : Time} {y : Fin (Fintype.card V)} {j i r : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i)) (hji : j < i)
    (hzj : Healing.cutZ Q.params.toParams Q.gst ≤ Q.trace.time j)
    {B D : Blk Q.params} {CV}
    (hfu : AC.FastUpdateAt Q.trace.projAC y j r D CV)
    (hBD : Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D)
    (hslot : Q.params.slot (Q.trace.time i) ≤ r + 2)
    (hf : 2 * ((voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2).committee (r + 1) ∩
      {z | Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time i)}ᶜ).ncard <
      Q.params.committeeSize)
    (hext : ∀ x q e, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time q) →
      AC.VoteAt Q.trace.projAC x q e → Q.trace.time q ≤ Q.trace.time i →
      e.msg.slot = r + 1 → AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg B)
    {ell : ACLabel (goldilocksNode Q.params)}
    (hc : Q.trace.projAC.CallAt y i ell) (hcall : ell.call = .toFG)
    (hjoin : AC.joined Q.params (Q.trace.projAC.state y i) (Q.trace.time i))
    (hib : Q.trace.time i ≤ Q.deadline) (hic : Q.trace.time i ≤ c)
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ Q.deadline → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline →
      Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : ∀ q, j ≤ q → q ≤ i → B ∈ (Q.trace.state y q).fg.tree →
      Healing.Growing.HZ Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state y q).fg.σ B.root).h) :
    (∃ r R, Generic.ReportAt Q.trace y r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
      R ∈ (Q.trace.state y r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R) ∨
    ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key z ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
      R ∈ (Q.trace.state z r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R ∧
      ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h :=
  final_report_row_of_fast_update_origin_upTo (T := Q.deadline) Q hcover hy hji hzj hfu hBD hslot hf
      hext hc hcall hjoin hib hib hic hO1 hO2 hhigh

set_option backward.isDefEq.respectTransparency false in
/-- Time-scoped form (writes by `T`) of `final_report_row_by_sign_gap`.
 **The report row of a validator by its signing deadline.** After a post-drain slot `u`
(`gbar ≤ t_u`, `c_z ≤ t_u + 6Δ`) with signing window `[t_{u+1} + 2Δ, t_{u+1} + 2Δ + G·Δ]` by `c`
and the deadline, a validator `y` honest through the window reports above `B` by `c`, or some
earlier strictly higher held report above `B` exists by `c`. The report is at `y`'s first signing
tick in the window (`SignGapAt`); its fast lock is the latest completed update of slot `r ≥ u`:
the slot-`u` update at the window start when `y` signs there, a later renewal otherwise.
Compositional inputs: `hsupply`, every such update of `y` by the window end is fast on a block
above `B` (for `r = u`, `final_post_drain_update_selection` with `final_renewal_fast_update`; for
`r > u`, the renewal selection); `hext`, every honest slot-`r + 1` vote by the window end extends
`B` (for `r = u`, `final_post_drain_next_votes_extend`; for `r > u`, open); `hO1`/`hO2`/`hhigh`,
the anchor target's compatibility and height. -/
theorem final_report_row_by_sign_gap_upTo (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} (hmargin : AC.gbar Q.gst ≤ Q.params.ts u)
    (hzu : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u + 6 * Q.params.Δ)
    (hpub : Q.params.toParams.IsPublic (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ))
    (hbound :
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ)
        ≤ Q.deadline)
    {T : Time} (hWT : (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ)
        ≤ T) {c : Time} (hwc :
            (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ) ≤ c)
    {y : Fin (Fintype.card V)}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst)
          (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ)))
    {B : Blk Q.params}
    (hsupply : ∀ r j lr, u ≤ r → Q.trace.time j ≤
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ) →
      AC.UpdateAt Q.trace.projAC y j r lr →
      ∃ D CV, AC.FastUpdateAt Q.trace.projAC y j r D CV ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D)
    (hext : ∀ r, u ≤ r → ∀ x q e, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time q) →
      AC.VoteAt Q.trace.projAC x q e → Q.trace.time q ≤
          (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ) →
      e.msg.slot = r + 1 → AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg B)
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ T → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s T →
      Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : ∀ q, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time q) →
      Q.params.ts u + 6 * Q.params.Δ ≤ Q.trace.time q → Q.trace.time q ≤
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ) →
      B ∈ (Q.trace.state y q).fg.tree →
      Healing.Growing.HZ Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state y q).fg.σ B.root).h) :
    (∃ r R, Generic.ReportAt Q.trace y r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
      R ∈ (Q.trace.state y r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R) ∨
    ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key z ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
      R ∈ (Q.trace.state z r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R ∧
      ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hd := Q.params.toParams.hΔ
  have hm := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid
  have h0 := Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid
  have hsucc : Q.params.ts (u + 1 : Nat) = Q.params.ts u + 4 * Q.params.Δ := by
    simp only [AC.ACParams.ts]; push_cast; ring
  have hG : (0 : Time) ≤ (A.signGap : Time) * Q.params.Δ := by positivity
  have hb0 : 0 ≤ (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ) := by
    simp only [AC.ACParams.ts]; positivity
  have hyle : ∀ t, t ≤
      (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ)
      → Q.run.2.key y ∉ Q.run.2.faultyAt t :=
    fun t ht hf => hy (Q.run.2.faultyAt_mono (ht.trans (le_max_right _ _)) hf)
  have hgu : AC.gbar Q.gst ≤ (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ) := by linarith
  have haw : ∀ t, AC.gbar Q.gst ≤ t → t ≤
      (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ)
      → Q.trace.awake y t := fun t hgt hte =>
    (final_native_regime Q hbound).2.2.2.1 y t (hyle t hte) hgt hte
  obtain ⟨t, hbt, htb, hpt, hst⟩ :=
    (Obligations.signGapAt_of_assumptions A (Model.pubOf Q.run.1) Q.hn).of_public
      (y := y) hb0 hpub
  -- the latest completed update before `y`'s first signing tick, and that tick's report call
  obtain ⟨j, r, lr, i, ell, hu, hji, hc, hcall, hti, hur, hslot⟩ :
      ∃ j r lr i ell, AC.UpdateAt Q.trace.projAC y j r lr ∧ j < i ∧
        Q.trace.projAC.CallAt y i ell ∧ ell.call = .toFG ∧ Q.trace.time i = t ∧ u ≤ r ∧
        Q.params.slot t ≤ r + 2 := by
    rcases hbt.eq_or_lt with heq | hstrict
    · obtain ⟨k, l, hk⟩ := Simulation.projectedTrace_update_of_awake S policy Q.run.2 Q.hn
        Q.valid Q.noCollision (y := y) (r := u) (b := AC.gbar Q.gst)
        (hyle _ (by linarith)) hmargin (fun t' hlo hhi => haw t' hlo (by linarith))
      have hkt : Q.trace.time k = t := by
        rw [← heq, show Q.trace.time k = Q.params.ts u + 6 * Q.params.Δ from hk.2.2.1, hsucc]
        ring
      obtain ⟨i, ell, hki, hc, hcall, hti, -⟩ := Simulation.projectedTrace_report_after_update S
        policy Q.run.2 Q.hn Q.valid hk (by rw [hkt]; exact hst)
      refine ⟨k, u, l, i, ell, hk, hki, hc, hcall, hti.trans hkt, le_rfl, ?_⟩
      have hsl : Q.params.slot t = u + 1 := by
        rw [← hkt, show Q.trace.time k = Q.params.ts u + 6 * Q.params.Δ from hk.2.2.1]
        apply AC.slot_of_mem Q.params (u + 1)
        all_goals simp only [AC.ACParams.ts]; push_cast; linarith
      omega
    · obtain ⟨r, hur, hrt, hslot⟩ := Healing.Growing.completed_renewal_slot (hb0.trans hbt)
        hstrict
      obtain ⟨i, ell, hc, hcall, hti⟩ := Simulation.projectedTrace_toFG_of_signing_time S policy
        Q.run.2 Q.hn Q.valid (hyle t htb) hpt (haw t (hgu.trans hbt) htb) hst
      obtain ⟨j, lr, hu, hji, -⟩ := final_completed_renewal_update Q (hti ▸ hyle t htb)
        (hti ▸ htb.trans hbound) hmargin hur (hti ▸ hrt)
      exact ⟨j, r, lr, i, ell, hu, hji, hc, hcall, hti, hur, hslot⟩
  have hyi : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i) := hti ▸ hyle t htb
  have hib : Q.trace.time i ≤ Q.deadline := hti ▸ htb.trans hbound
  have hjoin := final_joined_after_renewal Q hyi hmargin (hti ▸ hbt) hib
  have htj : Q.trace.time j = Q.params.ts r + 6 * Q.params.Δ := hu.2.2.1
  have hjt : Q.trace.time j ≤ t := hti ▸ hm hji.le
  have hur' : Q.params.ts u ≤ Q.params.ts r := (AC.ts_le_iff Q.params).mpr (by exact_mod_cast hur)
  obtain ⟨D, CV, hfu, hBD⟩ := hsupply r j lr hur (hjt.trans htb) hu
  have hnext : Q.params.ts (r + 1 : Nat) ≤ Q.trace.time i := by
    have : Q.params.ts (r + 1 : Nat) = Q.params.ts r + 4 * Q.params.Δ := by
      simp only [AC.ACParams.ts]; push_cast; ring
    rw [hti]; linarith
  have hg1 : AC.gbar Q.gst ≤ Q.params.ts (r + 1 : Nat) :=
    hmargin.trans ((AC.ts_le_iff Q.params).mpr (by exact_mod_cast (by omega : u ≤ r + 1)))
  exact final_report_row_of_fast_update_origin_upTo Q hcover hyi hji (by linarith) hfu hBD
    (hti ▸ hslot)
    ((final_native_regime Q hib).2.2.2.2.2.1 (Q.trace.time i) (h0 i) le_rfl (r + 1) hg1 hnext)
    (fun x q e hx hv hq hs => hext r hur x q e hx hv (hq.trans (hti ▸ htb)) hs) hc hcall hjoin
    hib ((hti ▸ htb).trans hWT) (hti ▸ htb.trans hwc) hO1 hO2
    (fun q hjq hqi => hhigh q (hyle _ ((hm hqi).trans (hti ▸ htb))) (by linarith [hm hjq])
      ((hm hqi).trans (hti ▸ htb)))

set_option backward.isDefEq.respectTransparency false in
/-- **The report row of a validator by its signing deadline.** After a post-drain slot `u`
(`gbar ≤ t_u`, `c_z ≤ t_u + 6Δ`) with signing window `[t_{u+1} + 2Δ, t_{u+1} + 2Δ + G·Δ]` by `c`
and the deadline, a validator `y` honest through the window reports above `B` by `c`, or some
earlier strictly higher held report above `B` exists by `c`. The report is at `y`'s first signing
tick in the window (`SignGapAt`); its fast lock is the latest completed update of slot `r ≥ u`:
the slot-`u` update at the window start when `y` signs there, a later renewal otherwise.
Compositional inputs: `hsupply`, every such update of `y` by the window end is fast on a block
above `B` (for `r = u`, `final_post_drain_update_selection` with `final_renewal_fast_update`; for
`r > u`, the renewal selection); `hext`, every honest slot-`r + 1` vote by the window end extends
`B` (for `r = u`, `final_post_drain_next_votes_extend`; for `r > u`, open); `hO1`/`hO2`/`hhigh`,
the anchor target's compatibility and height. -/
theorem final_report_row_by_sign_gap (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} (hmargin : AC.gbar Q.gst ≤ Q.params.ts u)
    (hzu : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u + 6 * Q.params.Δ)
    (hpub : Q.params.toParams.IsPublic (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ))
    (hbound :
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ)
        ≤ Q.deadline) {c : Time} (hwc :
            (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ) ≤ c)
    {y : Fin (Fintype.card V)}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst)
          (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ)))
    {B : Blk Q.params}
    (hsupply : ∀ r j lr, u ≤ r → Q.trace.time j ≤
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ) →
      AC.UpdateAt Q.trace.projAC y j r lr →
      ∃ D CV, AC.FastUpdateAt Q.trace.projAC y j r D CV ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D)
    (hext : ∀ r, u ≤ r → ∀ x q e, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time q) →
      AC.VoteAt Q.trace.projAC x q e → Q.trace.time q ≤
          (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ) →
      e.msg.slot = r + 1 → AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg B)
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ Q.deadline → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline →
      Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : ∀ q, Q.params.ts u + 6 * Q.params.Δ ≤ Q.trace.time q → Q.trace.time q ≤
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ) →
      B ∈ (Q.trace.state y q).fg.tree →
      Healing.Growing.HZ Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state y q).fg.σ B.root).h) :
    (∃ r R, Generic.ReportAt Q.trace y r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
      R ∈ (Q.trace.state y r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R) ∨
    ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key z ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
      R ∈ (Q.trace.state z r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R ∧
      ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h :=
  final_report_row_by_sign_gap_upTo (T := Q.deadline) Q hcover hmargin hzu hpub hbound hbound hwc hy
      hsupply hext hO1 hO2 (fun q _ => hhigh q)

set_option backward.isDefEq.respectTransparency false in
/-- **The native report cover.** The report cover of `final_seed_height_native` for nodes honest
at `d` after the signing window of a post-drain slot `u`: each such node reports above `B` by `c`,
or some strictly higher held report above `B` exists by `c`. Rows are
`final_report_row_by_sign_gap`, assembled by `final_report_cover_of_acquisition`; the inputs are
those of the row, `hsupply` and `hhigh` for every validator. -/
theorem final_report_cover_by_sign_gap (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} (hmargin : AC.gbar Q.gst ≤ Q.params.ts u)
    (hzu : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u + 6 * Q.params.Δ)
    (hpub : Q.params.toParams.IsPublic (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ))
    (hbound :
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ)
        ≤ Q.deadline) {c d : Time} (hwc :
            (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ) ≤ c)
    (hd : max (Healing.cutZ Q.params.toParams Q.gst)
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ) ≤ d)
    {B : Blk Q.params}
    (hsupply : ∀ y r j lr, u ≤ r → Q.trace.time j ≤
        (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ) →
      AC.UpdateAt Q.trace.projAC y j r lr →
      ∃ D CV, AC.FastUpdateAt Q.trace.projAC y j r D CV ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D)
    (hext : ∀ r, u ≤ r → ∀ x q e, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time q) →
      AC.VoteAt Q.trace.projAC x q e → Q.trace.time q ≤
          (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ) →
      e.msg.slot = r + 1 → AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg B)
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ Q.deadline → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline →
      Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : ∀ y q, Q.params.ts u + 6 * Q.params.Δ ≤ Q.trace.time q →
      Q.trace.time q ≤
          (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ)
          → B ∈ (Q.trace.state y q).fg.tree →
      Healing.Growing.HZ Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state y q).fg.σ B.root).h) :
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
      ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h :=
  final_report_cover_of_acquisition Q fun z hz =>
    final_report_row_by_sign_gap Q hcover hmargin hzu hpub hbound hwc
      (fun hf => hz (Q.run.2.faultyAt_mono hd hf)) (hsupply z) hext hO1 hO2 (hhigh z)

set_option backward.isDefEq.respectTransparency false in
/-- Time-scoped form (writes by `T`) of `final_report_cover_post_drain`.
 **The post-drain native report cover.** `final_report_cover_by_sign_gap` for the head `B`
of a post-drain unanimous slot `u` (the designated proposer's own slot-`u` block), without the
renewal inputs: after `u` either some strictly higher held report above `B` exists by the window
end (`final_renewal_inputs`, escape case, through `final_higher_report_of_escape`), or the
updates of slots `r > u` are fast above `B` and the votes of slots `> u + 1` extend it; slot `u`
itself is `final_post_drain_fast_update` and `final_post_drain_next_votes_extend`. The conclusion
is the report cover of `final_seed_height_native`. -/
theorem final_report_cover_post_drain_upTo (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    {B : Blk Q.params} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    (hzu : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u + 6 * Q.params.Δ)
    (hpub : Q.params.toParams.IsPublic (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ))
    (hbound : (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ) ≤ Q.deadline)
    {T : Time} (hWT : (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ)
        ≤ T) {c d : Time}
    (hwc : (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ) ≤ c)
    (hd : max (Healing.cutZ Q.params.toParams Q.gst) (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ) ≤ d)
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ T → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s T →
      Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : ∀ y q, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time q) →
      Q.params.ts u + 6 * Q.params.Δ ≤ Q.trace.time q →
      Q.trace.time q ≤ (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ) → B ∈ (Q.trace.state y q).fg.tree →
      Healing.Growing.HZ Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state y q).fg.σ B.root).h) :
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
      ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h := by
  have hΔ := Q.params.toParams.hΔ
  have hG : (0 : Time) ≤ (A.signGap : Time) * Q.params.Δ := by positivity
  have hsucc : Q.params.ts (u + 1 : Nat) = Q.params.ts u + 4 * Q.params.Δ := by
    simp only [AC.ACParams.ts]; push_cast; ring
  have hTb : Q.params.ts u + 6 * Q.params.Δ ≤ Q.deadline := by linarith
  have hmargin : AC.gbar Q.gst ≤ Q.params.ts u := by linarith
  have hBU := (own_proposal_accepted Q ho hta
    (fun h => hz (Q.run.2.faultyAt_mono (le_add_of_nonneg_right hΔ.le) h))).2.2.2
  have hu0 : 0 < u := by
    rw [Healing.drainTime_eq] at hR
    have := (AC.ts_le_iff Q.params).1 hR
    push_cast at this
    omega
  have ha0 : 0 ≤ a := by
    obtain ⟨⟨_, i, _, _, _, _, hi⟩, _⟩ := hreset
    exact hi ▸ Simulation.projectedTrace_time_nonneg S _ Q.run.2 Q.hn Q.valid i
  have hai : a < Q.params.ts u := (Healing.lt_drainTime (sp := Q.params) ha0).trans_le hR
  have has : Q.params.slot a < u + 1 := by
    by_contra hc
    have := (AC.ts_le_iff_le_slot Q.params ha0 (u : Int)).mpr (by omega)
    linarith
  have hun := final_post_drain_unanimous Q hreset hcover le_rfl hR (by linarith) hBs ho hta
    hdes hz
  rcases final_renewal_inputs Q hreset hcover hBU hBs hu0
      (fun x j e hx hv hjd hs => hun x j e hx hv hs hjd) hgu (hR.trans (by linarith)) hTb
      (T := (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ)) hbound with hesc | ⟨hsup, hvot⟩
  · exact Or.inr (final_higher_report_of_escape Q hbound hwc hesc)
  have hnext := final_post_drain_next_votes_extend Q hbound hBU hBs hgu (by linarith)
    (fun x j e hx hv hjb hs => hun x j e hx hv hs (hjb.trans hbound)) hreset hcover has
  refine final_report_cover_of_acquisition Q fun y hy => ?_
  have hyw : ∀ t, t ≤ (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ) → Q.run.2.key y ∉ Q.run.2.faultyAt t :=
    fun t ht hf => hy (Q.run.2.faultyAt_mono (ht.trans ((le_max_right _ _).trans hd)) hf)
  refine final_report_row_by_sign_gap_upTo Q hcover hmargin hzu hpub hbound hWT hwc
    (fun hf => hy (Q.run.2.faultyAt_mono hd hf)) ?_ ?_ hO1 hO2 (hhigh y)
  · intro r j lr hur hj hup
    rcases hur.lt_or_eq with hlt | rfl
    · exact hsup y r j lr (hyw _ hj) hlt hj hup
    · obtain ⟨-, hfast⟩ := final_post_drain_fast_update Q hreset hcover hR hgu hTb hBs ho hta
        hdes hz (hyw _ hj) hup
      exact ⟨_, _, hfast, .refl⟩
  · intro r hur x q e hx hv hq hs
    rcases hur.lt_or_eq with hlt | rfl
    · exact hvot r hlt x q e hx hv hq hs
    · exact hnext x q e hx hv hq hs

set_option backward.isDefEq.respectTransparency false in
/-- **The post-drain native report cover.** `final_report_cover_by_sign_gap` for the head `B`
of a post-drain unanimous slot `u` (the designated proposer's own slot-`u` block), without the
renewal inputs: after `u` either some strictly higher held report above `B` exists by the window
end (`final_renewal_inputs`, escape case, through `final_higher_report_of_escape`), or the
updates of slots `r > u` are fast above `B` and the votes of slots `> u + 1` extend it; slot `u`
itself is `final_post_drain_fast_update` and `final_post_drain_next_votes_extend`. The conclusion
is the report cover of `final_seed_height_native`. -/
theorem final_report_cover_post_drain (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    {B : Blk Q.params} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    (hzu : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u + 6 * Q.params.Δ)
    (hpub : Q.params.toParams.IsPublic (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ))
    (hbound : (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ) ≤ Q.deadline) {c d : Time}
    (hwc : (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ) ≤ c)
    (hd : max (Healing.cutZ Q.params.toParams Q.gst) (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ) ≤ d)
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ Q.deadline → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline →
      Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : ∀ y q, Q.params.ts u + 6 * Q.params.Δ ≤ Q.trace.time q →
      Q.trace.time q ≤ (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ) → B ∈ (Q.trace.state y q).fg.tree →
      Healing.Growing.HZ Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state y q).fg.σ B.root).h) :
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
      ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h :=
  final_report_cover_post_drain_upTo (T := Q.deadline) Q hreset hcover hR hgu hBs ho hta hdes hz hzu
      hpub hbound hbound hwc hd hO1 hO2
      (fun y q _ => hhigh y q)

set_option backward.isDefEq.respectTransparency false in
/-- **The post-drain native report cover, with origin compatibility discharged.**
`final_report_cover_post_drain` without its `hO1`/`hO2` inputs: the high and healed origins
written by the signing-window end compare with `B`, or a strictly higher held report above `B`
exists by then (`final_post_drain_origins_compatible`), which is the cover's second disjunct. -/
theorem final_report_cover_post_drain_native (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    {B : Blk Q.params} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    (hzu : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u + 6 * Q.params.Δ)
    (hpub : Q.params.toParams.IsPublic (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ))
    (hbound : (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ) ≤ Q.deadline) {c d : Time}
    (hwc : (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ) ≤ c)
    (hd : max (Healing.cutZ Q.params.toParams Q.gst) (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ) ≤ d)
    (hhigh : ∀ y q, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time q) →
      Q.params.ts u + 6 * Q.params.Δ ≤ Q.trace.time q →
      Q.trace.time q ≤ (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ) → B ∈ (Q.trace.state y q).fg.tree →
      Healing.Growing.HZ Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state y q).fg.σ B.root).h) :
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
      ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h := by
  have hΔ := Q.params.toParams.hΔ
  have hG : (0 : Time) ≤ (A.signGap : Time) * Q.params.Δ := by positivity
  have hsucc : Q.params.ts (u + 1 : Nat) = Q.params.ts u + 4 * Q.params.Δ := by
    simp only [AC.ACParams.ts]; push_cast; ring
  have hTb : Q.params.ts u + 6 * Q.params.Δ ≤ Q.deadline := by linarith
  have hBU := (own_proposal_accepted Q ho hta
    (fun h => hz (Q.run.2.faultyAt_mono (le_add_of_nonneg_right hΔ.le) h))).2.2.2
  have hu0 : 0 < u := by
    rw [Healing.drainTime_eq] at hR
    have := (AC.ts_le_iff Q.params).1 hR
    push_cast at this
    omega
  have hun := final_post_drain_unanimous Q hreset hcover le_rfl hR (by linarith) hBs ho hta
    hdes hz
  rcases final_post_drain_origins_compatible Q hreset hcover hBU hBs hu0
      (fun x j e hx hv hjd hs => hun x j e hx hv hs hjd) hgu (hR.trans (by linarith)) hTb
      hbound with hesc | ⟨hO1, hO2⟩
  · exact Or.inr (final_higher_report_of_escape Q hbound hwc hesc)
  · exact final_report_cover_post_drain_upTo Q hreset hcover hR hgu hBs ho hta hdes hz hzu hpub
      hbound le_rfl hwc hd hO1 hO2 hhigh

end Consensus.Goldilocks.Dynasty.FinalProgress

end
