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
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- An AC `toFG` return at a projected call is a report of the run. -/
private theorem final_reportAt_of_toFGAt (Q : FinalQueryAt S A V cfg M)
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
theorem final_report_of_recent_fast_lock (Q : FinalQueryAt S A V cfg M)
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
/-- `final_report_of_recent_fast_lock` in the case `Φ.F ⪯ X`, with the candidate status of `B`
from `final_held_origin_viable`: a held high target `B ⪯ X`, compatible with every bounded high
origin and healed member, lies below the report of a bounded cut whose frame holds `X`. -/
theorem final_report_of_recent_fast_lock_held (Q : FinalQueryAt S A V cfg M) {a : Time}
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
      Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R := by
  have hac := projectedTrace_acRun S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn
    Q.valid rfl Q.noCollision
  obtain ⟨-, hPhiU⟩ := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg j)).localRun hy
    ((Trace.upTo_callAt Q.trace.projAC).mpr ⟨le_rfl, hc⟩)
  exact final_report_of_recent_fast_lock Q hy hc hcall hjoin hl hf hs hXr hBX
    (Or.inl ⟨hX, (final_held_origin_viable Q hcover hy hc hjb hO1 hO2 hhigh hBt).imp_right
      fun h => h.mono hPhiU⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The reading frame of an honest `toFG` cut holds a block that the reader holds and that
extends the reader's finalized block. With `Kernel.Provenance.held_locks_on_chain`, which gives
every held lock a held block, this reduces `X ∈ Φ.tree` in `final_report_of_recent_fast_lock` to
`Φ.F ⪯ X`. -/
theorem final_toFG_frame_mem (Q : FinalQueryAt S A V cfg M)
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
theorem final_report_cover_of_acquisition (Q : FinalQueryAt S A V cfg M)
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
private theorem final_held_of_anc (Q : FinalQueryAt S A V cfg M)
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
private theorem final_height_le_of_anc (Q : FinalQueryAt S A V cfg M)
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
/-- **The per-node report row, finality branch.** At an honest joined `toFG` cut `(y, j)` by the
deadline, holding a recent fast lock on a held block `X` that extends the reader's finalized
block, a held-or-finalized high target `B ⪯ X`, compatible with every bounded high origin and
healed member, lies below the cut's held report. The finalized block is compared with `B`: below
it the report extends the finalized block, above it `final_held_origin_viable` makes `B` a
candidate. -/
theorem final_report_row_of_finality_below (Q : FinalQueryAt S A V cfg M) {a : Time}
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
      Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R := by
  have hX := final_toFG_frame_mem Q hy hc hXy hFX
  have hF : ell.frame.F = (Q.trace.state y j).fg.F := by
    rw [Simulation.projectedTrace_call_frame S _ Q.run.2 Q.hn (Compose.projAC_callAt.mp hc),
      Node.frame_eq]
    rfl
  rcases Anc.total (Simulation.projectedTrace_honest_blocks_coherent S _ Q.run.2 Q.hn Q.valid
      Q.noCollision) hFX hBX with hFB | hBF
  · exact final_report_of_recent_fast_lock_held Q hcover hy hc hcall hjoin hjb hl hf hs hXr hBX
      hX (final_toFG_frame_mem Q hy hc (final_held_of_anc Q hy hXy hBX) hFB) hO1 hO2 hhigh
  · exact final_report_of_recent_fast_lock Q hy hc hcall hjoin hl hf hs hXr hBX
      (Or.inl ⟨hX, Or.inr (hF ▸ hBF)⟩)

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
theorem final_report_row (Q : FinalQueryAt S A V cfg M) {a : Time}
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
      ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h := by
  rcases final_finality_below_origin_or_higher_report Q hcover hy hjb ho hrj with
    hFX | ⟨z, r', e, C, hz, hr'j, hC, hCz, hXC, hlt⟩
  · obtain ⟨R, hR, hRy, hBR⟩ := final_report_row_of_finality_below Q hcover hy hc hcall hjoin
      hjb hl hf hs hXr hXy hFX hBX hO1 hO2 hhigh
    exact Or.inl ⟨j, R, hR, hjc, hy, hRy, hBR⟩
  · have hz' : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r') :=
      fun h => hz (Q.run.2.faultyAt_mono (le_max_right _ _) h)
    have hXz := final_held_of_anc Q hz' hCz hXC
    have hr'c : Q.trace.time r' ≤ c := (Simulation.projectedTrace_time_mono S _ Q.run.2 Q.hn
      Q.valid hr'j.le).trans hjc
    exact Or.inr ⟨z, r', C, final_reportAt_of_toFGAt Q hC, hr'c, hz, hCz, hBX.trans hXC,
      (final_height_le_of_anc Q hz' hXz hBX).trans_lt hlt⟩

end Consensus.Goldilocks.Dynasty.FinalProgress

end
