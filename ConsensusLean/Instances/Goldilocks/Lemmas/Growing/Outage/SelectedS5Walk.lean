module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedS5Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected-law vote walks and read-point lock compatibility -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

/-- Under Hi, the actual AC vote walk extends the protected prefix. -/
theorem vote_extends_of_hi_at_with {i : Nat} (hinv : OutageLockInvWith D i) {y : Fin sp.n}
    (hy : y ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ℓ e)
    (hHi : HiAt tr H D.P y i)
    (hL : ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) L D.P) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P := by
  have hd := D.hrun.time_nonneg i
  have hr := (D.acRun.upTo hd).localRun
  have hcT := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  have hth := D.call_le_horizon y i ⟨_, projAC_callAt.mp hc.1⟩
  have hfr := (D.hrun.cutLaw y i _ (projAC_callAt.mp hc.1) hy).1
  obtain ⟨hΦ, hΦU⟩ := AC.frameIn_of_callAt hr hy hcT.1
  have hhead := (AC.castAt_specU hr.toU hy hcT).2.2.2
  have hdomA := AC.voteDomain_ancU hr.toU D.hrun.vstart hy hcT
  have hne : (ℓ.frame.viableTree (AC.voteDomain sp e.readPoint ℓ.frame e.msg.slot)).Nonempty ∨
      ℓ.frame.tree ⊆ AC.voteDomain sp e.readPoint ℓ.frame e.msg.slot := by
    by_cases hv :
        (ℓ.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓ.frame e.msg.slot)).Nonempty
    · exact Or.inl (hv.mono AC.viableTree_voterBlockTree_subset_voteDomain)
    · exact Or.inr (AC.voteDomain_eq_tree_of_not_viable hv).ge
  rw [hfr] at hdomA hne hL hhead hΦU
  have hanc := anc_getHead_of_hi_with D hinv hy hth hHi e.readPoint (tr.time i)
    (AC.mergedVoteView sp e.readPoint (Node.frame (tr.state y i)) e.msg.slot)
    ((e.msg.slot : Int) - 1) (fun B hB => AC.voteDomain_subset_tree hB) hdomA hne hL
  exact ⟨_, hΦU (AC.getHead_mem_of_finalized_mem (hfr ▸ hΦ).rooted.1
    (Frame.viableTree_subset.trans AC.voteDomain_subset_tree) _ _ _ _), hhead.symm, hanc⟩

/-- Read-point locks, including the cast's optimistic lock, stay compatible. -/
theorem readPoint_liveLockBlocks_compatible_at_with {i : Nat} (hinv : OutageLockInvWith D i)
    {y : Fin sp.n} (hy : y ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ℓ e)
    (hpos : 0 < sp.slot (tr.time i)) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hBP : Anc (tr.HonestBlocksAt H) B D.P) :
    ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) L B := by
  intro L hL
  have hU := D.coherent
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hd := D.hrun.time_nonneg i
  have hm := D.hrun.time_mono
  have hcall : tr.IsCall y i := ⟨_, projAC_callAt.mp hc.1⟩
  have hr := D.acRun.upTo hd
  have hcT := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  obtain ⟨hΦ, hΦU⟩ := AC.frameIn_of_callAt hr.localRun hy hcT.1
  obtain ⟨l', hl', B₀, hB₀, hB₀r, _, rfl⟩ := AC.mem_liveLockBlocks hΦ hL
  obtain ⟨B', hB', hB'r, h⟩ :=
    AC.readPoint_locks_provenance_strict hr hy hcT hpos l' hl'
  obtain rfl : B₀ = B' := hΦ.coherent.1 hB₀ hB' (hB₀r.trans hB'r.symm)
  refine compatible_of_anc_right hU hBP
    (compatible_of_anc_left hU ((AC.viableAncestor_anc hΦ hB₀).2.mono hΦU) ?_)
  rcases h with ⟨l, hl, B₁, hB₁, hB₁r, hanc⟩ | ⟨B₁, CV, hfl, hcut, hanc⟩
  · have ht : ∀ k < i, tr.time k ≤ tr.time i := fun k hk => hm hk.le
    have hp := projAC_stateWith (D.hrun.upTo hd).toLocalRun hy i
    rw [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC y ht,
      Trace.upTo_state tr y ht] at hp
    rw [Trace.upTo_state tr.projAC y ht, hp] at hl
    obtain ⟨L', hL', hL'r, hcomp⟩ := hinv.locks_at_call le_rfl hy hcall l hl
    have hLU : L' ∈ tr.HonestBlocksAt H := ⟨y, i, _, hd, ht, hy, hL'⟩
    obtain rfl : B₁ = L' := hU.1 (hΦU hB₁) hLU (hB₁r.trans hL'r.symm)
    exact compatible_of_anc_left hU (hanc.mono hΦU) hcomp
  · obtain ⟨_, hfl⟩ := (AC.upTo_optimisticLockAt hm).mp hfl
    refine compatible_of_anc_left hU (hanc.mono hΦU)
      (fastLock_compatible_at_with D hinv.toOutageVoteInvWith hy (Or.inr hfl)
        (fun v hv hvH => ?_) fun hsK => D.hzc _ ?_ ⟨y, i, hy, hcall, le_rfl⟩)
    · obtain ⟨j, hj, e', hve, he'⟩ := hcut v hv hvH
      obtain ⟨hjd, hve⟩ := AC.upTo_voteAt.mp hve
      exact ⟨j, hj, e', hVoteAt_iff.mpr ⟨D.hrun.antitone hjd hvH, hve⟩, he'⟩
    · have hlt : tr.time i < sp.ts ((sp.slot (tr.time i) + 1 : Nat) : Int) := by
        by_contra hge
        have := (AC.ts_le_iff_le_slot sp hd ((sp.slot (tr.time i) + 1 : Nat) : Int)).mp
          (not_lt.mp hge)
        omega
      change sp.slot (tr.time i) ≤ D.j₀ + sp.k at hsK
      have hK := ts_le_ts (sp := sp) hsK
      have hts : sp.ts ((sp.slot (tr.time i) + 1 : Nat) : Int) =
          sp.ts (sp.slot (tr.time i) : Nat) + 4 * sp.Δ := by
        simp only [ACParams.ts]; push_cast; ring
      linarith only [hlt, hts, hK, hΔ]

end Consensus.Goldilocks.Compose.Growing

end
