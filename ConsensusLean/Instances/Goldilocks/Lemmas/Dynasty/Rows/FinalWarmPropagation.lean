module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWarmParent
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalClientInputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalStepInputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalLiveLockVeto
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Compatibility
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeVoteHeads
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalUpdate
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeFinalizedHead
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeHealthyPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeVoteLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshUpdate
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Update
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Warm-parent ancestry from early-call propagation -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

/-- Resolved honest votes supply confirmation and fast selection extending
the common floor. No lock compatibility is needed until the veto check. -/
theorem final_renewal_selection (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {j r : Nat} {B : Blk Q.params}
    {ell : ACLabel (goldilocksNode Q.params)}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    (hu : AC.UpdateAt Q.trace.projAC y j r ell)
    (hjb : Q.trace.time j ≤ Q.deadline)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts r)
    (hBg : B.root ≠ Q.params.genesisRoot)
    (hFB : Anc (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) ell.frame.F B)
    (hext : ∀ x q e, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time q) →
      AC.VoteAt Q.trace.projAC x q e → Q.trace.time q ≤ Q.trace.time j → e.msg.slot = r →
      AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg B) :
    ∃ C, AC.getConfirmation Q.params (Q.trace.projAC.state y j) ell.frame r = some C ∧
      Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B C ∧
      ∃ D, AC.fastSelect Q.params (Q.trace.projAC.state y j) ell.frame r C = some D ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D := by
  have hrpos : 0 < r := by
    by_contra hn
    have hrzero : r = 0 := by omega
    subst r
    have hg := AC.gbar_nonneg Q.gst
    simp only [AC.ACParams.ts, Nat.cast_zero, mul_zero] at hm
    linarith [Q.params.toParams.hΔ]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrpos)
  let r := s + 1
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let tr := Q.trace
  let H := fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hr := hac.localRun
  obtain ⟨hb, hnet, hboot, hawake, hf, hcs, hnr, _⟩ := final_native_regime Q hjb
  have hd := hr.time_nonneg j
  have hS := Simulation.projectedTrace_healthyBaseUpTo S policy Q.run.2 Q.hn
    Q.valid Q.noCollision hnet hd (hjb.trans Q.deadline_bounded) hboot
    (fun x hx t hgt htd => hawake x t (hr.antitone htd hx) hgt htd)
    (hf _ hd le_rfl) (hcs _ hd le_rfl)
  have hu' := (AC.upTo_updateAt hr.time_mono).mpr ⟨le_rfl, hu⟩
  have hs := Trace.upTo_state tr.projAC y (d := tr.time j) (i := j)
    (fun q hq => hr.time_mono hq.le)
  have hPhi := AC.frameIn_of_callAt hS.run.localRun hy hu'.1
  have ht : tr.time j = Q.params.ts r + 6 * Q.params.Δ := hu.2.2.1
  have hg : AC.gbar Q.gst ≤ Q.params.ts r := by linarith [Q.params.toParams.hΔ]
  have hsub := RunTrace.honestBlocks_upTo_subset (H := H) hr.time_mono hd
  have receipt : ∀ x ∈ H (tr.time j), ∀ q e,
      AC.VoteAt (tr.projAC.upTo (tr.time j)) x q e → e.msg.slot = r →
      e.msg ∈ (tr.projAC.state y j).pool r ∧
        AC.resolutionTime (tr.projAC.state y j) ell.frame e.msg <
          AC.ETime.of (Q.params.ts r + 2 * Q.params.Δ) := by
    intro x hx q e hv her
    obtain ⟨hqt, hv0⟩ := AC.upTo_voteAt.mp hv
    obtain ⟨W, hW, hWr, hBW⟩ := hext x q e (hr.antitone hqt hx) hv0 hqt her
    have hF : ∀ R ∈ (tr.upTo (tr.time j)).HonestBlocks (H (tr.time j)),
        R.root = e.msg.head →
        Anc ((tr.upTo (tr.time j)).HonestBlocks (H (tr.time j))) ell.frame.F R := by
      intro R hR hRr
      have hWR : W = R := hr.coherent.1 hW (hsub hR) (hWr.trans hRr.symm)
      exact Simulation.projectedTrace_anc_upTo_of_right S policy Q.run.2 Q.hn
        Q.valid Q.noCollision hd hR (hFB.trans (hWR ▸ hBW))
    have hrestarts : ∀ q, ACTrace.RestartAt (tr.projAC.upTo (tr.time j)) y q →
        tr.time q ≤ AC.gbar Q.gst := by
      intro q hq
      obtain ⟨hqt, hq⟩ := ACTrace.upTo_restartAt.mp hq
      exact hnr y q (hr.antitone hqt hy) hq hqt
    obtain ⟨E, hE, hEr, hEu, hmem, hvs, hbs⟩ := AC.late_vote_held_of_frame_before
      hS hy hu'.1 hm (by change _ ≤ tr.time j; rw [ht]; linarith [Q.params.toParams.hΔ])
      le_rfl
      (fun _ _ t _ => Compose.ac_deadline_le_of_restarts
        (a := Q.params.ts r) (fun q _ hq => (hrestarts q hq).trans hg) t)
      (fun q _ hq => (hrestarts q hq).trans_lt (by linarith [Q.params.toParams.hΔ]))
      hx hv her hF
    change e.msg ∈ ((tr.projAC.upTo (tr.time j)).state y j).pool r at hmem
    change ((tr.projAC.upTo (tr.time j)).state y j).voteStamp e.msg < _ at hvs
    change ((tr.projAC.upTo (tr.time j)).state y j).blockStamp e.msg.head < _ at hbs
    rw [hs] at hmem hvs hbs
    exact ⟨hmem, AC.resolutionTime_lt_of hPhi.1 hE hEr (her ▸ hEu) hvs hbs⟩
  have hres : ∀ v ∈ ((tr.projAC.upTo (tr.time j)).state y j).pool r,
      v.val ∈ H (tr.time j) →
      AC.resolutionTime ((tr.projAC.upTo (tr.time j)).state y j) ell.frame v <
        AC.ETime.of (Q.params.ts r + 2 * Q.params.Δ) := by
    intro v hv hvH
    obtain ⟨q, _, e, he, rfl⟩ := hS.run.honest.pool_vote y hy j r v hv hvH
    rw [hs]
    exact (receipt _ hvH q e he
      (AC.state_pool_slotU Q.params hS.run.localRun.toU hS.run.vstart hy j r _ hv)).2
  have hbatch := Simulation.projectedTrace_warm_vote_batch S policy Q.run.2 Q.hn
    Q.valid Q.noCollision hnet hb hboot hawake hf hcs hnr hm
    (show Q.params.ts r + Q.params.Δ ≤ tr.time j by rw [ht]; linarith [Q.params.toParams.hΔ])
    (show tr.time j ≤ tr.time j from le_rfl)
  have hH : (voteK S policy Q.run.2).committee r ∩ H (tr.time j) ⊆
      {x | x ∈ H (tr.time j) ∧ ∃ v ∈ ((tr.projAC.upTo (tr.time j)).state y j).pool r,
        v.val = x} := by
    rintro x hx
    obtain ⟨q, e, hv, her, hqt⟩ := hbatch x hx
    have hqj : tr.time q ≤ tr.time j := by rw [ht]; linarith [Q.params.toParams.hΔ]
    have hv' := AC.upTo_voteAt.mpr ⟨hqj, hv⟩
    refine ⟨hx.2, e.msg, ?_, ?_⟩
    · rw [hs]
      exact (receipt x hx.2 q e hv' her).1
    · obtain ⟨ellq, hc⟩ := hv'
      exact (AC.castAt_specU hS.run.localRun.toU hx.2 hc).1
  have hcount := Set.ncard_le_ncard hH
  have hcs' := hS.cs2 r hg (by
    change Q.params.ts r ≤ tr.time j
    rw [ht]
    linarith [Q.params.toParams.hΔ])
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard
    ((voteK S policy Q.run.2).committee r) (H (tr.time j)) (Set.toFinite _)
  rw [hS.hsize, Set.sdiff_eq_compl_inter, Set.inter_comm (H (tr.time j))ᶜ] at hsplit
  change ((voteK S policy Q.run.2).committee r ∩ H (tr.time j)).ncard +
    ((voteK S policy Q.run.2).committee r ∩ (H (tr.time j))ᶜ).ncard =
      Q.params.committeeSize at hsplit
  change 2 * ((voteK S policy Q.run.2).committee r ∩ (H (tr.time j))ᶜ).ncard <
    Q.params.committeeSize at hcs'
  have hhalf : Q.params.committeeSize ≤
      2 * {x | x ∈ H (tr.time j) ∧
        ∃ v ∈ ((tr.projAC.upTo (tr.time j)).state y j).pool r, v.val = x}.ncard := by omega
  have hext' : ∀ x ∈ H (tr.time j), ∀ q e,
      AC.VoteAt (tr.projAC.upTo (tr.time j)) x q e → e.msg.slot = r →
      AC.VoteExtends ((tr.upTo (tr.time j)).HonestBlocks (H (tr.time j))) e.msg B := by
    intro x hx q e hv her
    obtain ⟨R, hR, hRr, _⟩ := AC.honest_headU hS.run.toU hx hv
    obtain ⟨hqt, hv0⟩ := AC.upTo_voteAt.mp hv
    obtain ⟨W, hW, hWr, hBW⟩ := hext x q e (hr.antitone hqt hx) hv0 hqt her
    have hWR : W = R := hr.coherent.1 hW (hsub hR) (hWr.trans hRr.symm)
    exact ⟨R, hR, hRr, Simulation.projectedTrace_anc_upTo_of_right S policy Q.run.2
      Q.hn Q.valid Q.noCollision hd hR (hWR ▸ hBW)⟩
  obtain ⟨C, hconf, hBC, hD⟩ := AC.update_extends_of_resolved_votes (s := s) hS.run
    (voteK S policy Q.run.2) (fun v hv => hS.hP.1 y hy j r v hv)
    hcs' hext' hy hu' hhalf hres
  obtain ⟨D, hfast, hBD⟩ := hD hBg
  change AC.getConfirmation Q.params ((tr.projAC.upTo (tr.time j)).state y j)
    ell.frame r = some C at hconf
  change AC.fastSelect Q.params ((tr.projAC.upTo (tr.time j)).state y j)
    ell.frame r C = some D at hfast
  rw [hs] at hconf hfast
  exact ⟨C, hconf, hBC.mono hsub, D, hfast, hBD.mono hsub⟩

/-- A warm honest proposal supplies both selections at an actual honest update.
The final query supplies the regime and all counted observation budgets. -/
theorem final_warm_update_selection (Q : HealthyQueryAt S A V cfg M cap)
    {s₀ u k : Nat} {z : Fin (Fintype.card V)} {B : Blk Q.params} {hi : Time}
    {m : Nat} {top : Prop} {J : Blk Q.params}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (Q.params.ts s₀) hi m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u)
    (hub : Q.params.ts u + Q.params.Δ ≤ hi)
    (hp : Generic.HonestProposal Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) u z k B)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)}
    (hu : AC.UpdateAt Q.trace.projAC y j u ell)
    (hj : Q.trace.time j ≤ hi) (hB : B ∈ ell.frame.tree) :
    AC.getConfirmation Q.params (Q.trace.projAC.state y j) ell.frame u = some B ∧
      AC.fastSelect Q.params (Q.trace.projAC.state y j) ell.frame u B = some B := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let facts := selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget
  have crossing := selectedCrossingFacts S policy Q.run.2 Q.hn
    (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) facts
    (by funext y i pair q root j
        exact propext (selectedQuorumFacts_counted_iff S (cfg.policies M) Q.run
          Q.hn Q.valid Q.noCollision Q.observationBudget y i pair q root j))
  obtain ⟨hb, hnet, hboot, hawake, hf, hcs, hnr, hhorizon⟩ := final_native_regime Q hdl
  obtain ⟨q, _, ho, ht, _⟩ := final_honest_proposal_source Q hp
  exact Simulation.projectedTrace_warm_update_selection S policy Q.run.2 Q.hn
    Q.valid Q.noCollision facts crossing (win.mono le_rfl hub)
    (fun horizon hh => hub.trans (hhorizon horizon hh))
    (fun y j hy _ _ cfg C root k hc => facts.live_mono cfg _ _
      (final_counted_budget_at Q hy hc hdl) hub)
    hnet hb hboot hawake hf hcs hnr hm hwarm hub hp.slot ho ht hp.designated hp.honest
    hy hu hj hB

/-- Warm proposal geometry holds at the supplied update, not merely at an
existentially chosen update with the same clock. -/
theorem final_warm_renewal_frame_at (Q : HealthyQueryAt S A V cfg M cap)
    {s₀ u k r : Nat} {z : Fin (Fintype.card V)} {B : Blk Q.params} {hi : Time}
    {m : Nat} {top : Prop} {J : Blk Q.params}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (Q.params.ts s₀) hi m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u) (hur : u ≤ r)
    (hp : Generic.HonestProposal Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) u z k B)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)}
    (hu : AC.UpdateAt Q.trace.projAC y j r ell) (hj : Q.trace.time j ≤ hi) :
    B ∈ ell.frame.tree ∧ ell.frame.Anc ell.frame.F B ∧
      B ∈ ell.frame.viableHeads ∧ B ∈ ell.frame.viableTree ell.frame.tree ∧
        ell.frame.viableAncestor B = B := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hd := Q.params.toParams.hΔ
  have hsu : Q.params.ts s₀ ≤ Q.params.ts u :=
    (AC.ts_le_iff Q.params).mpr (by have := Q.params.two_le_k; omega)
  have hru : Q.params.ts u ≤ Q.params.ts r :=
    (AC.ts_le_iff Q.params).mpr (by exact_mod_cast hur)
  have hgu : AC.gbar Q.gst ≤ Q.params.ts u := by linarith
  obtain ⟨_, hnet, _, _, _, _, hnr, hhorizon⟩ := final_native_regime Q hdl
  let facts := selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget
  have crossing := selectedCrossingFacts S policy Q.run.2 Q.hn
    (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) facts
    (by funext y i pair q root j
        exact propext (selectedQuorumFacts_counted_iff S (cfg.policies M) Q.run
          Q.hn Q.valid Q.noCollision Q.observationBudget y i pair q root j))
  obtain ⟨q, _, ho, ht, _⟩ := final_honest_proposal_source Q hp
  have hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time (q + 1)) := by
    rw [ht]
    exact fun h => hp.honest (Q.run.2.faultyAt_mono (le_add_of_nonneg_right hd.le) h)
  exact Simulation.projectedTrace_proposal_viable_at_call S policy Q.run.2 Q.hn
    Q.valid Q.noCollision facts crossing (win.mono hsu le_rfl) hhorizon
    (fun _ _ hy _ _ _ _ _ _ hc => final_counted_budget_at Q hy hc hdl)
    (Simulation.projectedTrace_relay S policy Q.run.2 Q.hn Q.valid Q.noCollision hnet)
    (fun y j hy hr hj => hnr y j hy (Compose.projAC_restartAt.mpr hr) hj)
    ho hz ht hp.slot hgu hy hj hu.1 (by
      change Q.params.ts u + Q.params.Δ ≤ Q.trace.time j
      have htj : Q.trace.time j = Q.params.ts r + 6 * Q.params.Δ := hu.2.2.1
      rw [htj]
      linarith)

/-- Every completed warm renewal holds the original proposal as a viable
head. Later selections may extend it rather than equal it. -/
theorem final_warm_renewal_frame (Q : HealthyQueryAt S A V cfg M cap)
    {s₀ u k r : Nat} {z : Fin (Fintype.card V)} {B : Blk Q.params} {hi : Time}
    {m : Nat} {top : Prop} {J : Blk Q.params}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (Q.params.ts s₀) hi m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u)
    (hur : u ≤ r)
    (hub : Q.params.ts r + 6 * Q.params.Δ ≤ hi)
    (hp : Generic.HonestProposal Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) u z k B)
    {y : Fin (Fintype.card V)}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.params.ts r + 6 * Q.params.Δ)) :
    ∃ j ell, AC.UpdateAt Q.trace.projAC y j r ell ∧
      Q.trace.time j = Q.params.ts r + 6 * Q.params.Δ ∧
      B ∈ ell.frame.viableTree ell.frame.tree ∧
      ell.frame.viableAncestor B = B ∧ B ∈ ell.frame.viableHeads := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hd := Q.params.toParams.hΔ
  have hsu : Q.params.ts s₀ ≤ Q.params.ts u :=
    (AC.ts_le_iff Q.params).mpr (by have := Q.params.two_le_k; omega)
  have hru : Q.params.ts u ≤ Q.params.ts r :=
    (AC.ts_le_iff Q.params).mpr (by exact_mod_cast hur)
  have hgu : AC.gbar Q.gst ≤ Q.params.ts u := by linarith
  obtain ⟨hb, hnet, hboot, hawake, hf, hcs, hnr, hhorizon⟩ := final_native_regime Q hdl
  obtain ⟨j, ell, hu⟩ := Simulation.projectedTrace_update_of_awake S policy Q.run.2 Q.hn
    Q.valid Q.noCollision (b := AC.gbar Q.gst) hy (hgu.trans hru) (by
      intro t hlo hhi
      exact hawake y t (fun h => hy (Q.run.2.faultyAt_mono hhi h)) hlo (hhi.trans hub))
  have ht : Q.trace.time j = Q.params.ts r + 6 * Q.params.Δ := hu.2.2.1
  have hj : Q.trace.time j ≤ hi := ht ▸ hub
  have hyj : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) := ht ▸ hy
  obtain ⟨_, _, hhead, hvi, hva⟩ :=
    final_warm_renewal_frame_at Q hdl win hm hwarm hur hp hyj hu hj
  exact ⟨j, ell, hu, ht, hvi, hva, hhead⟩

/-- Every warm honest reader has the boundary update, holding the proposal as
a viable head with both selections resolved to it. Lock veto is separate. -/
theorem final_warm_boundary_update (Q : HealthyQueryAt S A V cfg M cap)
    {s₀ u k : Nat} {z : Fin (Fintype.card V)} {B : Blk Q.params} {hi : Time}
    {m : Nat} {top : Prop} {J : Blk Q.params}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (Q.params.ts s₀) hi m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u)
    (hub : Q.params.ts u + 6 * Q.params.Δ ≤ hi)
    (hp : Generic.HonestProposal Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) u z k B)
    {y : Fin (Fintype.card V)}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.params.ts u + 6 * Q.params.Δ)) :
    ∃ j ell, AC.UpdateAt Q.trace.projAC y j u ell ∧
      Q.trace.time j = Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ∧
      B ∈ ell.frame.viableTree ell.frame.tree ∧
      AC.getConfirmation Q.params (Q.trace.projAC.state y j) ell.frame u = some B ∧
      AC.fastSelect Q.params (Q.trace.projAC.state y j) ell.frame u B = some B ∧
      ell.frame.viableAncestor B = B ∧ B ∈ ell.frame.viableHeads := by
  obtain ⟨j, ell, hu, ht, hvi, hva, hhead⟩ :=
    final_warm_renewal_frame Q hdl win hm hwarm le_rfl hub hp hy
  have hyj : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) := ht ▸ hy
  obtain ⟨hconf, hfast⟩ := final_warm_update_selection Q hdl win hm hwarm
    (by linarith [Q.params.toParams.hΔ]) hp hyj hu (ht ▸ hub)
    (Frame.viableTree_subset hvi)
  refine ⟨j, ell, hu, ?_, hvi, hconf, hfast, hva, hhead⟩
  rw [ht]
  simp only [AC.ACParams.ts]
  push_cast
  ring

/-- A warm honest proposal is not vetoed at the boundary update. The warm
window covers the next-slot optimistic origins, not only the target slot. -/
theorem final_warm_update_no_veto (Q : HealthyQueryAt S A V cfg M cap)
    {s₀ u k : Nat} {z : Fin (Fintype.card V)} {B : Blk Q.params} {hi : Time}
    {m : Nat} {top : Prop} {J : Blk Q.params}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (Q.params.ts s₀) hi m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u)
    (hub : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ≤ hi)
    (hp : Generic.HonestProposal Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) u z k B)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    {ell : ACLabel (goldilocksNode Q.params)} (hc : Q.trace.projAC.CallAt y i ell)
    (ht : Q.trace.time i = Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ)
    (hB : B ∈ ell.frame.tree) :
    ¬ AC.conflictsWithLock Q.params (Q.trace.projAC.state y i).locks ell.frame
      (Q.trace.time i) B := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let facts := selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget
  have crossing := selectedCrossingFacts S policy Q.run.2 Q.hn
    (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) facts
    (by funext y i pair q root j
        exact propext (selectedQuorumFacts_counted_iff S (cfg.policies M) Q.run
          Q.hn Q.valid Q.noCollision Q.observationBudget y i pair q root j))
  obtain ⟨hb, hnet, hboot, hawake, hf, hcs, hnr, hhorizon⟩ := final_native_regime Q hdl
  obtain ⟨q, _, ho, hta, _⟩ := final_honest_proposal_source Q hp
  have hlocks := Simulation.projectedTrace_warm_update_lock_compatible S policy Q.run.2 Q.hn
    Q.valid Q.noCollision facts crossing (win.mono le_rfl hub)
    (fun horizon hh => hub.trans (hhorizon horizon hh))
    (fun y j hy _ _ cfg C root k hc => facts.live_mono cfg _ _
      (final_counted_budget_at Q hy hc hdl) hub)
    hnet hb hboot hawake hf hcs hnr hm hwarm hub hp.slot ho hta hp.designated hp.honest
  have hslot : Q.params.slot (Q.trace.time i) = u + 1 := by
    rw [ht]
    apply AC.slot_of_mem
    · linarith [Q.params.toParams.hΔ]
    · rw [AC.ts_succ (u + 1), AC.ts_succ u]
      linarith [Q.params.toParams.hΔ]
  apply final_no_veto_of_live_lock_compatibility Q hy hc
    ((ht ▸ hub).trans hdl) hB
  intro l hl hlive L hL hr _
  exact hlocks y i hy ht.le l hl (hslot ▸ hlive) L hL hr

set_option backward.isDefEq.respectTransparency false in
/-- The final query's native receiving services propagate a warm honest
proposal `B` at slot `u` to a later honest proposal's held parent. The deadline
tick of `B`'s proposer supplies the early viable call, and warm unanimity makes
every honest slot-`(u + 1)` vote extend `B`. Health supplies the fault and
vote-committee bounds up to `hi ≤ Q.deadline` and excludes in-horizon restarts
after GST. The frame window and the warm proposal stay inputs. -/
theorem final_warm_parent_of_early_call (Q : HealthyQueryAt S A V cfg M cap)
    {lo hi : Time} {m s₀ u x : Nat} {top : Prop} {J B X : Blk Q.params}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) lo hi m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u)
    (hls : lo ≤ Q.params.ts s₀) (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {qB aB : Nat}
    (hoB : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z qB aB B)
    (hta : Q.trace.time aB = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    (hux : u + 2 ≤ x) {p : Fin (Fintype.card V)} {kX q : Nat}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (ht : Q.trace.time (q + 1) = Q.params.ts x) (hcut : Q.trace.time (q + 1) ≤ hi) :
    let st := ((Simulation.nativeTrace S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn).state p (q + 1)).fg
    ∀ pr, X.parent = some pr →
      ∃ P ∈ st.toStore.tree, P.root = pr ∧ B ∈ st.toStore.tree ∧ st.toStore.Anc B P := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  let facts := selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget
  have hΔ := Q.params.toParams.hΔ
  have crossing := selectedCrossingFacts S policy Q.run.2 Q.hn H facts
    (by funext y i pair q root j
        exact propext (selectedQuorumFacts_counted_iff S (cfg.policies M) Q.run
          Q.hn Q.valid Q.noCollision Q.observationBudget y i pair q root j))
  obtain ⟨-, hnet, hboot, hawake, hf, hcs, hnr, hhorizon⟩ := final_native_regime Q hdl
  have hN : Q.params.ts x ≤ hi := ht ▸ hcut
  have hu1x : Q.params.ts (u + 1 : Nat) ≤ Q.params.ts x :=
    (AC.ts_le_iff Q.params).mpr (by omega)
  have hk := Q.params.two_le_k
  have hsu : s₀ ≤ u := by omega
  have hsu' : Q.params.ts s₀ ≤ Q.params.ts u := (AC.ts_le_iff Q.params).mpr (by omega)
  have hg : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u := hm.trans hsu'
  have hnext : Q.params.ts (u + 1 : Nat) = Q.params.ts u + 4 * Q.params.Δ := by
    simp only [AC.ACParams.ts]
    push_cast
    ring
  have hUi : Q.params.ts u + Q.params.Δ ≤ hi := by linarith
  have hUd := hUi.trans hdl
  have hgu : AC.gbar Q.gst ≤ Q.params.ts u := by linarith
  obtain ⟨-, -, -, hawakeU, -, -, hnrU, hhorizonU⟩ := final_native_regime Q hUd
  obtain ⟨w, a, ellw, D, hw, hal, hau, hat, ha, hvi, hBD⟩ :=
    Simulation.projectedTrace_warm_early_viable_call S policy Q.run.2 Q.hn Q.valid
      Q.noCollision facts crossing (win.mono hls hUi) hhorizonU
      (fun _ _ hy _ _ _ _ _ _ hc => final_counted_budget_at Q hy hc hUd) hnet
      (fun y j hy hr hj => hnrU y j hy (Compose.projAC_restartAt.mpr hr) hj) hgu hsu hBs hoB
      hta hz (hawakeU z _ hz (by linarith) le_rfl)
  have hlo : lo ≤ Q.params.ts (u + 1 : Nat) := by linarith
  have hbudget : ∀ y j, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      lo ≤ Q.trace.time j → Q.trace.time j ≤ hi →
      ∀ pair votes root k, facts.Counted y j pair votes root k → facts.LiveBudget pair hi :=
    fun _ _ hy _ _ _ _ _ _ hc => final_counted_budget_at Q hy hc hdl
  have hU1 : Q.params.ts (u + 1 : Nat) + Q.params.Δ ≤ hi := by
    have : Q.params.ts (u + 2 : Nat) ≤ Q.params.ts x := (AC.ts_le_iff Q.params).mpr (by omega)
    have h2 : Q.params.ts (u + 2 : Nat) = Q.params.ts (u + 1 : Nat) + 4 * Q.params.Δ := by
      simp only [AC.ACParams.ts]
      push_cast
      ring
    linarith
  have hbase := Simulation.projectedTrace_warm_next_votes_extend S policy Q.run.2 Q.hn
    Q.valid Q.noCollision facts crossing (win.mono hls hU1)
    (final_native_regime Q (hU1.trans hdl)).2.2.2.2.2.2.2
    (fun _ _ hy _ _ _ _ _ _ hc => final_counted_budget_at Q hy hc (hU1.trans hdl)) hnet
    (hdl.trans Q.deadline_bounded) hboot hawake hf hcs hnr hm hwarm hU1 hBs hoB hta hdes hz
  have hlater := Simulation.projectedTrace_later_heads_of_early_call S policy Q.run.2 Q.hn
    Q.valid Q.noCollision hnet (hdl.trans Q.deadline_bounded) hboot hawake hf hcs hnr
    facts crossing
    (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid Q.noCollision)
    (fun _ _ _ _ hy hc => final_attest_input Q hy hc) win
    (heldStoreGeometry S policy Q.run.2 Q.hn hi Q.valid Q.noCollision) hhorizon
    hbudget hg hN hlo hBD hw (hls.trans (hsu'.trans hal)) (hau.trans hUi) ha hat hvi hbase
  apply final_warm_parent_ancestry Q hpX ho ht
  intro ell d pay hc hcall hd
  obtain ⟨_, _, _, _, _, _, htime, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time q) := by
    rw [htime, ht]
    intro hfa
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hfa
  exact (hlater x (by omega) le_rfl).2 hux p q ell hp hc hcall (htime.trans ht)
    (htime.le.trans hcut) d pay hd

/-- A warm proposal is extended by every later honest vote before the cutoff.
The native early-call induction supplies every successor slot. -/
theorem final_warm_later_votes_extend (Q : HealthyQueryAt S A V cfg M cap)
    {lo hi : Time} {m s₀ u k : Nat} {top : Prop} {J B : Blk Q.params}
    {z : Fin (Fintype.card V)}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) lo hi m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u)
    (hls : lo ≤ Q.params.ts s₀)
    (hub : Q.params.ts (u + 1 : Nat) + Q.params.Δ ≤ hi)
    (hp : Generic.HonestProposal Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) u z k B) :
    ∀ r, u + 1 ≤ r → ∀ y i e,
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i) →
      AC.VoteAt Q.trace.projAC y i e → Q.trace.time i ≤ hi → e.msg.slot = r →
      AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg B := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  let facts := selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget
  have crossing := selectedCrossingFacts S policy Q.run.2 Q.hn H facts
    (by funext y i pair q root j
        exact propext (selectedQuorumFacts_counted_iff S (cfg.policies M) Q.run
          Q.hn Q.valid Q.noCollision Q.observationBudget y i pair q root j))
  obtain ⟨hb, hnet, hboot, hawake, hf, hcs, hnr, hhorizon⟩ := final_native_regime Q hdl
  have hd := Q.params.toParams.hΔ
  have hsu : Q.params.ts s₀ ≤ Q.params.ts u :=
    (AC.ts_le_iff Q.params).mpr (by have := Q.params.two_le_k; omega)
  have hg : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u := hm.trans hsu
  have hgu : AC.gbar Q.gst ≤ Q.params.ts u := by linarith
  have hUi : Q.params.ts u + Q.params.Δ ≤ hi := by
    rw [AC.ts_succ] at hub
    linarith
  obtain ⟨q, _, ho, ht, _⟩ := final_honest_proposal_source Q hp
  obtain ⟨-, -, -, hawakeU, -, -, hnrU, hhorizonU⟩ :=
    final_native_regime Q (hUi.trans hdl)
  obtain ⟨w, a, ellw, D, hw, hal, hau, hat, ha, hvi, hBD⟩ :=
    Simulation.projectedTrace_warm_early_viable_call S policy Q.run.2 Q.hn Q.valid
      Q.noCollision facts crossing (win.mono hls hUi) hhorizonU
      (fun _ _ hy _ _ _ _ _ _ hc => final_counted_budget_at Q hy hc (hUi.trans hdl)) hnet
      (fun y j hy hr hj => hnrU y j hy (Compose.projAC_restartAt.mpr hr) hj)
      hgu (by have := Q.params.two_le_k; omega) hp.slot ho ht hp.honest
      (hawakeU z _ hp.honest (by linarith) le_rfl)
  have hbase := Simulation.projectedTrace_warm_next_votes_extend S policy Q.run.2 Q.hn
    Q.valid Q.noCollision facts crossing (win.mono hls hub)
    (final_native_regime Q (hub.trans hdl)).2.2.2.2.2.2.2
    (fun _ _ hy _ _ _ _ _ _ hc => final_counted_budget_at Q hy hc (hub.trans hdl)) hnet
    hb hboot hawake hf hcs hnr hm hwarm hub hp.slot ho ht hp.designated hp.honest
  intro r hur y i e hy hv hib he
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨ell, hc⟩ := hv
  have hslot := (AC.castAt_specU (hac.upTo (hac.localRun.time_nonneg i)).localRun.toU hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1.symm.trans he
  change Q.params.slot (Q.trace.time i) = r at hslot
  have hN : Q.params.ts r ≤ hi := by
    apply le_trans ?_ hib
    exact (AC.ts_le_iff_le_slot Q.params (hac.localRun.time_nonneg i) r).mpr
      (by change (r : Int) ≤ (Q.params.slot (Q.trace.time i) : Int); rw [hslot])
  have hlater := Simulation.projectedTrace_later_heads_of_early_call S policy Q.run.2 Q.hn
    Q.valid Q.noCollision hnet hb hboot hawake hf hcs hnr facts crossing
    (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid Q.noCollision)
    (fun _ _ _ _ hy hc => final_attest_input Q hy hc) win
    (heldStoreGeometry S policy Q.run.2 Q.hn hi Q.valid Q.noCollision) hhorizon
    (fun _ _ hy _ _ _ _ _ _ hc => final_counted_budget_at Q hy hc hdl)
    hg hN (hls.trans (by rw [AC.ts_succ]; linarith)) hBD hw
    (hls.trans (hsu.trans hal)) (hau.trans hUi) ha hat hvi hbase
  exact (hlater r hur le_rfl).1 y i e hy ⟨ell, hc⟩ hib he

/-- A warm renewal produces an extending fast update. Warm vote propagation
also discharges receiving-time live-lock compatibility. -/
theorem final_warm_renewal_supply (Q : HealthyQueryAt S A V cfg M cap)
    {lo hi : Time} {m s₀ u k r : Nat} {top : Prop} {J B : Blk Q.params}
    {z y : Fin (Fintype.card V)} {j : Nat}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) lo hi m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u) (hls : lo ≤ Q.params.ts s₀)
    (hub : Q.params.ts (u + 1 : Nat) + Q.params.Δ ≤ hi)
    (hp : Generic.HonestProposal Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) u z k B)
    (hur : u ≤ r)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)}
    (hu : AC.UpdateAt Q.trace.projAC y j r ell) (hj : Q.trace.time j ≤ hi) :
    ∃ D CV, AC.FastUpdateAt Q.trace.projAC y j r D CV ∧
      Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D ∧
      lo ≤ Q.trace.time j ∧ B ∈ ell.frame.viableHeads := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg j)
  have hPhi := AC.frameIn_of_callAt hr hy ((Trace.upTo_callAt _).mpr ⟨le_rfl, hu.1⟩)
  obtain ⟨hBt, hFB, hhead, _, _⟩ := final_warm_renewal_frame_at Q hdl
    (win.mono hls le_rfl) hm hwarm (by omega) hp hy hu hj
  have hFB' := hFB.mono hPhi.2
  have hBg : B.root ≠ Q.params.genesisRoot := by
    obtain ⟨G, hG, hGr, hGp⟩ := AC.genesis_mem_of_callU Q.params hr.toU hy j ell
      ((Trace.upTo_callAt _).mpr ⟨le_rfl, hu.1⟩)
    obtain ⟨q, _, ho, ht, _⟩ := final_honest_proposal_source Q hp
    have hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time (q + 1)) := by
      rw [ht]
      exact fun h => hp.honest (Q.run.2.faultyAt_mono
        (le_add_of_nonneg_right Q.params.toParams.hΔ.le) h)
    obtain ⟨_, d, _, _, _, _, _, hpar, _⟩ :=
      ownProposalAt_placement S policy Q.run.2 Q.hn Q.valid Q.noCollision ho hz
    intro heq
    have hBG : B = G := hac.localRun.coherent.1 (hPhi.2 hBt) hG (heq.trans hGr.symm)
    exact Option.some_ne_none d.head.root (hpar.symm.trans (hBG ▸ hGp))
  have hsr : Q.params.ts s₀ ≤ Q.params.ts r :=
    (AC.ts_le_iff Q.params).mpr (by have := Q.params.two_le_k; omega)
  have hselection : ∃ C, AC.getConfirmation Q.params (Q.trace.projAC.state y j)
      ell.frame r = some C ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B C ∧
      ∃ D, AC.fastSelect Q.params (Q.trace.projAC.state y j) ell.frame r C = some D ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D := by
    by_cases heq : r = u
    · subst r
      obtain ⟨hc, hf⟩ := final_warm_update_selection Q hdl (win.mono hls le_rfl)
        hm hwarm (by rw [AC.ts_succ] at hub; linarith [Q.params.toParams.hΔ])
        hp hy hu hj hBt
      exact ⟨B, hc, .refl, B, hf, .refl⟩
    · exact final_renewal_selection Q hy hu (hj.trans hdl) (hm.trans hsr) hBg hFB'
        (fun x q e hx hv hq he =>
          final_warm_later_votes_extend Q hdl win hm hwarm hls hub hp r (by omega)
            x q e hx hv (hq.trans hj) he)
  obtain ⟨C, hconf, hBC, D, hfast, hBD⟩ := hselection
  have hnv : ¬ AC.conflictsWithLock Q.params (Q.trace.projAC.state y j).locks
      ell.frame (Q.trace.time j) B := by
    by_cases heq : r = u
    · subst r
      have ht : Q.trace.time j = Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ := by
        have ht : Q.trace.time j = Q.params.ts u + 6 * Q.params.Δ := hu.2.2.1
        rw [ht, AC.ts_succ]
        ring
      exact final_warm_update_no_veto Q hdl (win.mono hls le_rfl) hm hwarm
        (ht ▸ hj) hp hy hu.1 ht hBt
    · let facts := selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
        Q.noCollision Q.observationBudget
      have crossing := selectedCrossingFacts S policy Q.run.2 Q.hn
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) facts
        (by funext y i pair q root j
            exact propext (selectedQuorumFacts_counted_iff S (cfg.policies M) Q.run
              Q.hn Q.valid Q.noCollision Q.observationBudget y i pair q root j))
      obtain ⟨hb, hnet, hboot, hawake, hf, hcs, hnr, hhorizon⟩ := final_native_regime Q hdl
      obtain ⟨q, _, ho, ht, _⟩ := final_honest_proposal_source Q hp
      have hlocks := Simulation.projectedTrace_warm_lock_compatible_of_later S policy
        Q.run.2 Q.hn Q.valid Q.noCollision facts crossing (win.mono hls le_rfl) hhorizon
        (fun _ _ hy _ _ _ _ _ _ hc => final_counted_budget_at Q hy hc hdl)
        hnet hb hboot hawake hf hcs hnr hm hwarm
        (by rw [AC.ts_succ] at hub; linarith [Q.params.toParams.hΔ]) le_rfl
        hp.slot ho ht hp.designated hp.honest
        (final_warm_later_votes_extend Q hdl win hm hwarm hls hub hp)
      have hslot : Q.params.slot (Q.trace.time j) = r + 1 := by
        have ht : Q.trace.time j = Q.params.ts r + 6 * Q.params.Δ := hu.2.2.1
        rw [ht]
        apply AC.slot_of_mem
        · rw [AC.ts_succ]
          linarith [Q.params.toParams.hΔ]
        · rw [AC.ts_succ (r + 1), AC.ts_succ r]
          linarith [Q.params.toParams.hΔ]
      apply final_no_veto_of_live_lock_compatibility Q hy hu.1 (hj.trans hdl) hBt
      intro l hl hlive L hL hr _
      apply hlocks y j hy hj l hl ?_ L hL hr
      change u + 1 ≤ l.slot + Q.params.k
      rw [hslot] at hlive
      omega
  obtain ⟨⟨hDt, _, _⟩, hDf⟩ := (AC.deepest_mem hfast).1
  have hBDf := ProtocolBlocks.Frame.anc_tree_of_anc_U hac.localRun.coherent
    hPhi.1 hPhi.2 hBt hBD hDt
  obtain ⟨W, CV, hfu, hBW⟩ := Simulation.projectedTrace_fast_update_of_unvetoed
    S policy Q.run.2 Q.hn Q.valid Q.noCollision hy hu hconf hBt hBg
    (ProtocolBlocks.Frame.anc_tree_of_anc_U hac.localRun.coherent hPhi.1 hPhi.2 hBt hBC
      (AC.deepest_mem hconf).1.1)
    hnv
    (hDf.trans (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard
      (AC.supporters_antitone Q.params _ ell.frame _ _ B D hBDf) (Set.toFinite _))))
  refine ⟨W, CV, hfu, hBW, ?_, hhead⟩
  have ht : Q.trace.time j = Q.params.ts r + 6 * Q.params.Δ := hu.2.2.1
  rw [ht]
  exact hls.trans (hsr.trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) Q.params.toParams.hΔ.le)))

end Consensus.Goldilocks.Dynasty.FinalProgress
end
