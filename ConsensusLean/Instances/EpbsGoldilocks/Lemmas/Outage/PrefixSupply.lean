module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Prefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Lemmas.Model.Laws

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}

/-- At an honest cut the finalized floor is genesis or has an honest confirmation origin
before the cut. Follow a quorum row to the lock in its actual attest-time state. -/
theorem outage_floor_anchored (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    {v : V} {i : Nat} (hi : HonestCut r v i) :
    Anchored r i ⟨(Reads.atCut r v i).node.fg.F.root, .pending⟩ := by
  let F := (Reads.atCut r v i).node.fg.F
  by_cases hg : F.root = ep.genesisRoot
  · exact Or.inl (congrArg (fun x => (⟨x, .pending⟩ : Node)) hg)
  let laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
  have hnonneg : 0 ≤ r.2.cutTime i := laws.cutTime_mono 0 i (Nat.zero_le i) hi.1
  have hhor := laws.cutTime_le_horizon i hi.1
  obtain ⟨Z, hZ, a, ha, hT, hon⟩ := outage_cache_honest_row hout hnonneg hhor (Or.inr rfl) hg
  obtain ⟨j, hj, t, o, hs, ho, hm⟩ := outage_held_row_released clean.1 hi.1 hZ ha hon
  obtain ⟨pre, post, hds, he, hw, l, hl, -, -, E, hE, hEr, -, X, hX, hXr, hEX⟩ :=
    attest_source_lock r hs ho hm
  have hcut : HonestCut r (r.2.key a.val) (j + 1) :=
    ⟨hj.trans_le hi.1, fun hf => hon (r.2.point.faultyAt_mono
      (laws.cutTime_mono (j + 1) i hj hi.1) hf)⟩
  have hsub : (Family.tickPre r (r.2.key a.val) j t pre).1.st.node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks clean.1 hcut.1 hcut.2
      (tickPre_store_sub clean.1 he hw hds h)
  have hCB := honestChildBinds_iff.mpr (honestChildBinds_of_run clean.1 clean.2)
  have hEl := runExtends_pending_of_anc hCB (hsub hE) (Goldilocks.Anc.mono hsub hEX) l.target.status
  rw [hEr, hT, hXr] at hEl
  rcases tickPre_locks_anchored clean.1 hcut he hw hds hl with hlG | ⟨c, hc, hlc⟩
  · -- The exact PENDING genesis node has no incoming refined edge.
    rw [hlG] at hEl
    obtain ⟨B, _, hpath⟩ := hEl
    rcases hpath.cases_tail with heq | ⟨u, _, D, hD, _, hstatus | ⟨_, C, hC, hCr, hbind⟩⟩
    · exact (hg (congrArg Node.root heq.symm)).elim
    · exact (hstatus.2.2 rfl).elim
    · obtain ⟨w, k, _, _, _, _, _, hC⟩ := hC
      have ht := (Goldilocks.Store.accepted_tree _ _ _ _
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w k)).1).2
      have heq := ht.1.1 hC ht.2.1 hCr
      rw [heq] at hbind
      have hnone : none = some D.root := hbind.1
      cases hnone
  · obtain ⟨w, k, p, hk, hkHon, hc⟩ := hc
    exact Or.inr ⟨c, ⟨w, k, p, hk.trans_le hj, hkHon, hc⟩, hEl.trans hlc⟩

/-- Bound the confirmation behind a ready read by the query time, including when
the read uses the finalized floor rather than its local confirmation record. -/
theorem outage_read_origin (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    {v : V} {u : Time} (ready : ReadyRead ep r v u) :
    let L := Reads.atCut r v (((epbsSystem ep V).trace r).endCut u)
    let a := confirmedRead r v u
    let f : Node := ⟨L.node.fg.F.root, .pending⟩
    (∃ s x, OriginBy r u s x ∧ 4 * r.1.ΔAC * s ≤ u ∧ RunExtends r a x) ∨
      (RunExtends r a f ∧ (f = ⟨ep.genesisRoot, .pending⟩ ∨
        ∃ s x, OriginBy r u s x ∧ 4 * r.1.ΔAC * s ≤ u ∧ RunExtends r f x)) := by
  let i := ((epbsSystem ep V).trace r).endCut u
  have hi : HonestCut r v i := honestCut_endCut clean.1 ready.1 ready.2.2.1
  have ht := cutTime_endCut_le clean.1 ready.1
  let laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
  have pack {a x : Node} (hx : EventWithin r i x) (hax : RunExtends r a x) :
      ∃ s x, OriginBy r u s x ∧ 4 * r.1.ΔAC * s ≤ u ∧ RunExtends r a x := by
    obtain ⟨w, j, p, hj, hw, hc⟩ := hx
    obtain ⟨s, hs⟩ := confirmedEvent_iff_exists_slot.mp hc
    have htime := (laws.cutTime_mono (j + 1) i hj hi.1).trans ht
    exact ⟨s, x, originBy_iff.mpr ⟨w, j, p, hj.trans_le hi.1, htime, hw, hs⟩,
      (slottedConfirmation_time clean.1 hs).1.trans htime, hax⟩
  rcases confirmed_read_below_floor_or_event clean.1 hi with hf | ⟨x, hx, ha⟩
  · refine Or.inr ⟨hf, ?_⟩
    rcases outage_floor_anchored clean hout hi with hg | ⟨x, hx, hfx⟩
    · exact Or.inl hg
    · exact Or.inr (pack hx hfx)
  · exact Or.inl (pack hx ha)

end Consensus.EpbsGoldilocks

end
