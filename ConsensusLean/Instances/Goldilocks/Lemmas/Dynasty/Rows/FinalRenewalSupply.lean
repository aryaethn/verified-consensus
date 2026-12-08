module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalUpdate
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalFloor
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalFramePersistence
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeNoVeto
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.CandidateRenewal
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Lemmas.Tactic.Linarith
public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

/-- Every completed warm renewal has an actual update strictly before the
reader. Neither a signing tick nor future reader honesty is assumed. -/
theorem final_completed_renewal_update (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {i u r : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hbound : Q.trace.time i ≤ Q.deadline)
    (hmargin : AC.gbar Q.gst ≤ Q.params.ts u)
    (hur : u ≤ r)
    (hcomplete : Q.params.ts r + 6 * Q.params.Δ < Q.trace.time i) :
    ∃ j ell, AC.UpdateAt Q.trace.projAC y j r ell ∧ j < i ∧
      Q.trace.time j = Q.params.ts r + 6 * Q.params.Δ := by
  have hr := Simulation.projectedTrace_localRun S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision
  have hstart : AC.gbar Q.gst ≤ Q.params.ts r :=
    hmargin.trans ((AC.ts_le_iff Q.params).mpr (by exact_mod_cast hur))
  obtain ⟨j, ell, hu⟩ := Simulation.projectedTrace_update_of_awake S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision
    (y := y) (r := r) (b := AC.gbar Q.gst)
    (fun hf => hy (Q.run.2.faultyAt_mono hcomplete.le hf)) hstart (by
      intro t hlo hhi
      have hti := hhi.trans hcomplete.le
      exact (final_native_regime Q hbound).2.2.2.1 y t
        (fun hf => hy (Q.run.2.faultyAt_mono hti hf)) hlo hti)
  refine ⟨j, ell, hu, ?_, hu.2.2.1⟩
  by_contra hn
  have hm : Q.trace.time i ≤ Q.trace.time j := hr.time_mono (show i ≤ j by omega)
  have ht : Q.trace.time j = Q.params.ts r + 6 * Q.params.Δ := hu.2.2.1
  linarith only [hm, ht, hcomplete]

/-- An unvetoed resolved extending selection becomes an actual extending fast update: the
selection kernel of `final_renewal_fast_update`, with no live lock conflicting with `B`. -/
theorem final_renewal_fast_update_unvetoed (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {j r : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)}
    (hu : AC.UpdateAt Q.trace.projAC y j r ell) {B C D : Blk Q.params}
    (hconf : AC.getConfirmation Q.params (Q.trace.projAC.state y j) ell.frame r = some C)
    (hfast : AC.fastSelect Q.params (Q.trace.projAC.state y j) ell.frame r C = some D)
    (hFB : Anc (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) ell.frame.F B)
    (hBg : B.root ≠ Q.params.genesisRoot)
    (hBC : Anc (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B C)
    (hBD : Anc (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D)
    (hnv : ¬ AC.conflictsWithLock Q.params (Q.trace.projAC.state y j).locks ell.frame
      (Q.trace.time j) B) :
    ∃ W CV, AC.FastUpdateAt Q.trace.projAC y j r W CV ∧
      Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B W := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg j)
  have hPhi := AC.frameIn_of_callAt hr hy ((Trace.upTo_callAt _).mpr ⟨le_rfl, hu.1⟩)
  obtain ⟨⟨hDt, _, _⟩, hDf⟩ := (AC.deepest_mem hfast).1
  have hBt := AC.frame_mem_of_between Q.params hac.localRun.coherent
    hPhi.1 hPhi.2 hDt hBD hFB
  have hBDf := ProtocolBlocks.Frame.anc_tree_of_anc_U hac.localRun.coherent
    hPhi.1 hPhi.2 hBt hBD hDt
  apply Simulation.projectedTrace_fast_update_of_unvetoed S policy Q.run.2 Q.hn
    Q.valid Q.noCollision hy hu hconf hBt hBg
    (ProtocolBlocks.Frame.anc_tree_of_anc_U hac.localRun.coherent hPhi.1 hPhi.2 hBt hBC
      (AC.deepest_mem hconf).1.1)
    hnv
  exact hDf.trans (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard
    (AC.supporters_antitone Q.params _ ell.frame _ _ B D hBDf) (Set.toFinite _)))

/-- A resolved extending selection becomes an actual extending fast update.
Only native frame coherence is used; lock compatibility is still a history input. -/
theorem final_renewal_fast_update (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {j r : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)}
    (hu : AC.UpdateAt Q.trace.projAC y j r ell) {B C D : Blk Q.params}
    (hconf : AC.getConfirmation Q.params (Q.trace.projAC.state y j) ell.frame r = some C)
    (hfast : AC.fastSelect Q.params (Q.trace.projAC.state y j) ell.frame r C = some D)
    (hFB : Anc (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) ell.frame.F B)
    (hBg : B.root ≠ Q.params.genesisRoot)
    (hBC : Anc (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B C)
    (hBD : Anc (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D)
    (hlocks : ∀ l ∈ (Q.trace.projAC.state y j).locks,
      ∀ L ∈ Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}),
      L.root = l.block → Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) L B) :
    ∃ W CV, AC.FastUpdateAt Q.trace.projAC y j r W CV ∧
      Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B W := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg j)
  have hPhi := AC.frameIn_of_callAt hr hy ((Trace.upTo_callAt _).mpr ⟨le_rfl, hu.1⟩)
  have hBt := AC.frame_mem_of_between Q.params hac.localRun.coherent
    hPhi.1 hPhi.2 (AC.deepest_mem hfast).1.1.1 hBD hFB
  exact final_renewal_fast_update_unvetoed Q hy hu hconf hfast hFB hBg hBC hBD
    (Simulation.projectedTrace_no_veto_of_lock_roots_compatible S policy Q.run.2 Q.hn
      Q.valid Q.noCollision hy hu.1 hBt hlocks)

/-- Choose a recent completed renewal even when the requested index is old.
Its moving floor supplies the original report contract's witness for that index. -/
theorem final_renewal_reader_witness (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {i u : Nat} {B : Blk Q.params}
    {ell : ACLabel (goldilocksNode Q.params)}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hc : Q.trace.projAC.CallAt y i ell)
    (hlo : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ < Q.trace.time i)
    (hmargin : AC.gbar Q.gst ≤ Q.params.ts u)
    {af bf : Time} {m : Nat} {top : Prop} {J : Blk Q.params}
    (win : Generic.FrameWindow Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) af bf m top J)
    (hbf : bf ≤ Q.deadline) (hhi : Q.trace.time i ≤ bf)
    (hsupply : ∀ r j lr, u ≤ r → Q.params.ts r + 6 * Q.params.Δ < Q.trace.time i →
      AC.UpdateAt Q.trace.projAC y j r lr →
      ∃ D CV, AC.FastUpdateAt Q.trace.projAC y j r D CV ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D ∧
        af ≤ Q.trace.time j ∧ B ∈ lr.frame.viableHeads)
    (hext : ∀ r, u ≤ r → ∀ x q e,
      Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time q) →
      AC.VoteAt Q.trace.projAC x q e → Q.trace.time q ≤ Q.trace.time i →
      e.msg.slot = r + 1 → AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg B) :
    ∀ r, u ≤ r → Q.params.ts r + 6 * Q.params.Δ < Q.trace.time i →
      ∃ j D CV, AC.FastUpdateAt Q.trace.projAC y j r D CV ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D ∧
        ∃ C X l, C ∈ ell.frame.viableTree ell.frame.tree ∧
          l ∈ (Q.trace.projAC.state y i).locks ∧
          X ∈ ell.frame.tree ∧ X.root = l.block ∧
          (ell.frame.viableAncestor X).root = C.root ∧ l.fast = true ∧ r ≤ l.slot ∧
          Anc (Q.trace.HonestBlocksAt
            (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B C := by
  have hr := Simulation.projectedTrace_localRun S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision
  obtain ⟨recent, hurecent, hrecent, hslot⟩ :=
    Healing.Growing.completed_renewal_slot (hr.time_nonneg i) hlo
  intro r hur hcomplete
  obtain ⟨j, lr, hu, hji, _⟩ := final_completed_renewal_update Q hy
    (hhi.trans hbf) hmargin hur hcomplete
  obtain ⟨D, CV, hfu, hBD, _, _⟩ := hsupply r j lr hur hcomplete hu
  let latest := max r recent
  have hul : u ≤ latest := hur.trans (le_max_left _ _)
  have hlatest : Q.params.ts latest + 6 * Q.params.Δ < Q.trace.time i := by
    rcases le_total r recent with h | h
    · simpa only [latest, max_eq_right h] using hrecent
    · simpa only [latest, max_eq_left h] using hcomplete
  obtain ⟨a, la, ha, hai, _⟩ := final_completed_renewal_update Q hy
    (hhi.trans hbf) hmargin hul hlatest
  obtain ⟨W, CW, hfw, hBW, halo, hhead⟩ := hsupply latest a la hul hlatest ha
  obtain ⟨hvi, _⟩ := final_viable_head_persists Q win hbf hy hai.le halo hhi ha.1 hc hhead
  have hnext : Q.params.ts (latest + 1 : Nat) ≤ Q.trace.time i := by
    have hd := Q.params.toParams.hΔ
    simp only [AC.ACParams.ts] at hlatest ⊢
    push_cast
    linarith
  have hgnext : AC.gbar Q.gst ≤ Q.params.ts (latest + 1 : Nat) :=
    hmargin.trans ((AC.ts_le_iff Q.params).mpr (by exact_mod_cast (by omega : u ≤ latest + 1)))
  have hf := (final_native_regime Q (hhi.trans hbf)).2.2.2.2.2.1
    (Q.trace.time i) (hr.time_nonneg i) le_rfl (latest + 1) hgnext hnext
  obtain ⟨C, X, l, hv, hl, hX, hXr, hproj, hfast, hls, hBC⟩ :=
    Simulation.native_reader_witness_of_fast_update S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision
      hy hai hfw hBW
      (final_viable_head_persists_interval Q win hbf hy halo hhi ha.1 hhead)
      (hslot.trans (Nat.add_le_add_right (le_max_right r recent) 2)) hf
      (hext latest hul) hc hvi
  exact ⟨j, D, CV, hfu, hBD, C, X, l, hv, hl, hX, hXr, hproj, hfast,
    (le_max_left r recent).trans hls, hBC⟩

end Consensus.Goldilocks.Dynasty.FinalProgress
end
