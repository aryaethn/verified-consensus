module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.SupplierFrames
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FreshLock
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The reader-local part of operational update selection

The pool and live-lock hypotheses belong to one honest update. Only receiving-node
execution is retained; no reset, cache-origin or service invariant is made static.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
variable {hold : Time}

/-- The update handler's post-state conclusions follow from its selected confirmation, for
any AC run of the trace's prefix up to the update cut with monotone earlier cut times. This is
local execution, independent of the historical source of the pool or locks. -/
theorem update_selection_of_confirmation_core_at {prop : Nat → Fin sp.n}
    {Hs : Set (Fin sp.n)} {U : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    {ini : Fin sp.n → AC.ACState sp.n} {y : Fin sp.n} {j u : Nat}
    (hac : AC.ACRun prop (tr.projAC.upTo (tr.time j)) Hs U ini)
    (hmono : ∀ k < j, tr.time k ≤ tr.time j)
    (hy : y ∈ Hs) {ell : ACLabel (goldilocksNode sp)}
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hu : AC.UpdateAt tr.projAC y j u ell)
    (hconf : AC.getConfirmation sp (tr.projAC.state y j) ell.frame u = some P)
    (hnv : ¬ AC.conflictsWithLock sp (tr.projAC.state y j).locks ell.frame (tr.time j) P) :
    tr.projAC.post j = AC.updateConfirmation sp (tr.projAC.state y j) ell.frame (tr.time j) u ∧
      (tr.projAC.post j).latestConfirmed =
        (AC.updateLatestConfirmed sp (tr.projAC.state y j) ell.frame P).latestConfirmed := by
  have hr := hac.localRun
  have hu' : AC.UpdateAt (tr.projAC.upTo (tr.time j)) y j u ell := by
    refine ⟨(Trace.upTo_callAt _).mpr ⟨le_rfl, hu.1⟩, hu.2.1, hu.2.2.1, ?_⟩
    simpa only [Trace.upTo_state tr.projAC y hmono,
      Trace.upTo_time] using hu.2.2.2
  have he := hr.exec j ell hu'.1.2 (hu'.1.1 ▸ hy)
  rw [hu'.1.1, hu.2.1] at he
  rw [Trace.upTo_state tr.projAC y hmono] at he
  rw [Trace.upTo_post, Trace.upTo_time] at he
  have h1 : tr.projAC.post j =
      (AC.acOnTick sp y (tr.projAC.state y j) ell.frame (tr.time j)).1 :=
    (congrArg Prod.fst he).symm
  have ht : tr.time j = sp.ts u + 6 * sp.Δ := hu.2.2.1
  have hslot : sp.slot (tr.time j) = u + 1 := by
    rw [ht]
    exact AC.slot_of_mem sp (u + 1)
      (by simp only [ACParams.ts]; push_cast; linarith only [sp.toParams.hΔ])
      (by simp only [ACParams.ts]; push_cast; linarith only [sp.toParams.hΔ])
  have hpost : tr.projAC.post j =
      AC.updateConfirmation sp (tr.projAC.state y j) ell.frame (tr.time j) u := by
    rw [h1]
    rw [AC.acOnTick_state_eq_phases]
    dsimp only
    have hn1 : ¬ tr.time j = sp.ts (u + 1 : Nat) + sp.Δ := by
      rw [ht]; simp only [ACParams.ts]; push_cast; linarith only [sp.toParams.hΔ]
    have h2 : tr.time j = sp.ts (u + 1 : Nat) + 2 * sp.Δ := by
      rw [ht]; simp only [ACParams.ts]; push_cast; ring
    have hj : AC.joined sp (tr.projAC.state y j) (tr.time j) := hu.2.2.2
    have hc2 : (tr.time j = sp.ts (u + 1 : Nat) + 2 * sp.Δ ∧ 0 < u + 1) = True :=
      eq_true ⟨h2, Nat.succ_pos u⟩
    rw [hslot]
    simp only [hj, not_true_eq_false, hn1, hc2, ↓reduceIte, Nat.add_sub_cancel]
  refine ⟨hpost, ?_⟩
  rw [hpost, AC.updateConfirmation_latestConfirmed_of_some hconf hnv]

/-- The update handler's post-state conclusions follow from its selected confirmation.
This is local execution, independent of the historical source of the pool or locks. -/
theorem update_selection_of_confirmation_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {j u : Nat}
    (hy : y ∈ H (tr.time j)) {ell : ACLabel (goldilocksNode sp)}
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hu : AC.UpdateAt tr.projAC y j u ell)
    (hconf : AC.getConfirmation sp (tr.projAC.state y j) ell.frame u = some P)
    (hnv : ¬ AC.conflictsWithLock sp (tr.projAC.state y j).locks ell.frame (tr.time j) P) :
    tr.projAC.post j = AC.updateConfirmation sp (tr.projAC.state y j) ell.frame (tr.time j) u ∧
      (tr.projAC.post j).latestConfirmed =
        (AC.updateLatestConfirmed sp (tr.projAC.state y j) ell.frame P).latestConfirmed := by
  have hac := Compose.goldilocks_ac_projection_from (hrun.upTo (hrun.time_nonneg j))
    (hnc.upTo (tr.time j))
  rw [RunTrace.upTo_projAC] at hac
  exact update_selection_of_confirmation_core_at hac (fun _ hk => hrun.time_mono hk.le) hy hu
    hconf hnv

/-- Live locks compatible with a frame block, in a coherent universe holding the AC run's
blocks, do not conflict with it at an honest call of that run's prefix. -/
theorem not_conflictsWithLock_of_compatible_core_at {prop : Nat → Fin sp.n}
    {Hs : Set (Fin sp.n)} {U W : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    {ini : Fin sp.n → AC.ACState sp.n} {y : Fin sp.n} {j : Nat}
    (hac : AC.ACRun prop (tr.projAC.upTo (tr.time j)) Hs U ini)
    (hUW : U ⊆ W) (hW : Coherent W) (hy : y ∈ Hs) {ell : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt y j ell) {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hPt : P ∈ ell.frame.tree)
    (hlocks : ∀ L ∈ AC.liveLockBlocks sp (tr.projAC.state y j).locks ell.frame (tr.time j),
      Compatible W L P) :
    ¬ AC.conflictsWithLock sp (tr.projAC.state y j).locks ell.frame (tr.time j) P := by
  obtain ⟨hPhi, hPhiU⟩ := AC.frameIn_of_callAt hac.localRun hy
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩)
  apply AC.not_conflictsWithLock_of_forall
  intro L hL
  rcases hlocks L hL with h | h
  · exact Or.inr (ProtocolBlocks.Frame.anc_tree_of_anc_U hW hPhi (hPhiU.trans hUW) hL.1 h hPt)
  · exact Or.inl (ProtocolBlocks.Frame.anc_tree_of_anc_U hW hPhi (hPhiU.trans hUW) hPt h hL.1)

/-- Early-resolved unanimous votes of the honest slot-`u` committee members and compatible live
locks determine the honest update. Only the pool's voters at the reading cut are counted: they are
committee members, fewer than half of the committee is faulty, and the members honest at the cut
all support `P`. -/
theorem ready_update_selection_of_pool_core_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {K : AC.CommitteeDict sp.n}
    {y : Fin sp.n} {j u : Nat} {ell : ACLabel (goldilocksNode sp)}
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time j))
    (hP : ∀ v ∈ (tr.projAC.state y j).pool u, v.val ∈ K.committee u)
    (hsize : (K.committee u).ncard = sp.committeeSize)
    (hcs2 : 2 * (K.committee u ∩ (H (tr.time j))ᶜ).ncard < sp.committeeSize)
    (hu : AC.UpdateAt tr.projAC y j u ell) (hPt : P ∈ ell.frame.tree)
    (hPg : P.root ≠ sp.genesisRoot)
    (hpool : ∀ v, v ∈ H (tr.time j) → v ∈ K.committee u →
      ∃ vote ∈ (tr.projAC.state y j).pool u,
      vote.val = v ∧ vote.head = P.root ∧
      AC.resolutionTime (tr.projAC.state y j) ell.frame vote < AC.ETime.of (sp.ts u + 2 * sp.Δ) ∧
      ∀ vote' ∈ (tr.projAC.state y j).pool u, vote'.val = v → vote' = vote)
    (hlocks : ∀ L ∈ AC.liveLockBlocks sp (tr.projAC.state y j).locks ell.frame (tr.time j),
      Compatible (tr.HonestBlocksAt H) L P) :
    AC.getConfirmation sp (tr.projAC.state y j) ell.frame u = some P ∧
      ¬ AC.conflictsWithLock sp (tr.projAC.state y j).locks ell.frame (tr.time j) P ∧
      AC.fastSelect sp (tr.projAC.state y j) ell.frame u P = some P ∧
      tr.projAC.post j = AC.updateConfirmation sp (tr.projAC.state y j) ell.frame (tr.time j) u ∧
      (tr.projAC.post j).latestConfirmed =
        (AC.updateLatestConfirmed sp (tr.projAC.state y j) ell.frame P).latestConfirmed := by
  have hd0 := hrun.time_nonneg j
  have hac0 := Compose.goldilocks_ac_projection_from (hrun.upTo hd0) (hnc.upTo (tr.time j))
  rw [RunTrace.upTo_projAC] at hac0
  have hr := hac0.localRun
  have hc : (tr.projAC.upTo (tr.time j)).CallAt y j ell :=
    (Trace.upTo_callAt _).mpr ⟨le_rfl, hu.1⟩
  have hPhi := (AC.frameIn_of_callAt hr hy hc).1
  have hU := Compose.Growing.honest_blocks_coherent hrun hnc
  let A := tr.projAC.state y j
  have hslots : ∀ vote ∈ A.pool u, vote.slot = u := by
    intro vote hm
    have hm' : vote ∈ ((tr.projAC.upTo (tr.time j)).state y j).pool u := by
      simpa only [Trace.upTo_state tr.projAC y (fun _ hk => hrun.time_mono hk.le)] using hm
    exact AC.state_pool_slotU sp hr.toU (fun _ => (hrun.upTo hd0).vstart _) hy j u vote hm'
  obtain ⟨hconf, hfast⟩ := AC.confirmation_of_unanimous_early_pool hPhi hPt hPg K hsize hP
    hcs2 hslots hpool
  have hnv : ¬ AC.conflictsWithLock sp A.locks ell.frame (tr.time j) P :=
    not_conflictsWithLock_of_compatible_core_at hac0
      (fun X hX => RunTrace.honestBlocks_upTo_subset hrun.time_mono hd0 hX) hU hy hu.1 hPt hlocks
  exact ⟨hconf, hnv, hfast, update_selection_of_confirmation_at hrun hnc hy hu hconf hnv⟩

/-- The finite-reset wrapper supplies execution, no collisions, and at the slot-`u` committee
its pool membership (P), size and CS2 at the reading cut (`committee_cs2_at`). -/
theorem ResetPremisesUpTo.ready_update_selection_of_pool_at {g ΔF a b : Time}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {j u : Nat} {ell : ACLabel (goldilocksNode sp)}
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time j)) (hjb : tr.time j ≤ b) (hgu : AC.gbar g ≤ sp.ts u)
    (hu : AC.UpdateAt tr.projAC y j u ell) (hPt : P ∈ ell.frame.tree)
    (hPg : P.root ≠ sp.genesisRoot)
    (hpool : ∀ v, v ∈ H (tr.time j) → v ∈ (Generic.dictOfTime sp cm).committee u →
      ∃ vote ∈ (tr.projAC.state y j).pool u,
      vote.val = v ∧ vote.head = P.root ∧
      AC.resolutionTime (tr.projAC.state y j) ell.frame vote < AC.ETime.of (sp.ts u + 2 * sp.Δ) ∧
      ∀ vote' ∈ (tr.projAC.state y j).pool u, vote'.val = v → vote' = vote)
    (hlocks : ∀ L ∈ AC.liveLockBlocks sp (tr.projAC.state y j).locks ell.frame (tr.time j),
      Compatible (tr.HonestBlocksAt H) L P) :
    AC.getConfirmation sp (tr.projAC.state y j) ell.frame u = some P ∧
      ¬ AC.conflictsWithLock sp (tr.projAC.state y j).locks ell.frame (tr.time j) P ∧
      AC.fastSelect sp (tr.projAC.state y j) ell.frame u P = some P ∧
      tr.projAC.post j = AC.updateConfirmation sp (tr.projAC.state y j) ell.frame (tr.time j) u ∧
      (tr.projAC.post j).latestConfirmed =
        (AC.updateLatestConfirmed sp (tr.projAC.state y j) ell.frame P).latestConfirmed :=
  ready_update_selection_of_pool_core_at hp.run hp.noColl hy
    (fun v hv => hp.committeeFacts.hP.1 _ y hy j (fun _ hk => hp.run.time_mono hk.le) u v hv)
    (hp.committeeFacts.hsize u)
    (hp.committee_cs2_at hgu (by
      have ht : tr.time j = sp.ts u + 6 * sp.Δ := hu.2.2.1
      linarith [sp.toParams.hΔ])
      (hp.run.time_nonneg j) hjb) hu hPt hPg hpool hlocks

end Consensus.Goldilocks.Healing.Growing

end
