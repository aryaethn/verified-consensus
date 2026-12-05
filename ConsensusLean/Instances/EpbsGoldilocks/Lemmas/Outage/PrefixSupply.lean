module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Prefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}

open Classical in
/-- Use the committee at the optimistic read itself, even before its HEAD deadline. -/
theorem outage_optimistic_committee_budget (hv : (epbsSystem ep V).Valid r)
    (hout : OutagePolicy r T b₀ b₁) : OptimisticCommitteeBudget r := by
  apply optimisticCommitteeBudget_iff.mpr
  intro s d hlo hh hhi hne
  have hΔ := r.1.ΔAC_pos
  have hd0 : 0 ≤ d := (mul_nonneg (by linarith) (Int.natCast_nonneg s)).trans hlo
  have hquot : d / (4 * r.1.ΔAC) = (s : Int) :=
    (Int.ediv_eq_iff_of_pos (by linarith)).mpr ⟨by linarith, by linarith⟩
  have hp : (Model.protoOf (epbsFamily ep) r.1).participationRole d = some (.c1 s) := by
    have hs := (congrArg Int.toNat hquot).trans (Int.toNat_natCast s)
    exact congrArg (fun n => some (Role.c1 n)) hs
  let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
  let η : Time := ((epbsContract ep).params.η : Time) * r.1.ΔAC
  have hη : 0 < η := by
    change 0 < ((12 * ep.k + 7 : Nat) : Time) * r.1.ΔAC
    positivity
  have hK : (epbsProgress ep V).toExternal.selected ((epbsSystem ep V).pt r).env
      ((epbsProgress ep V).toExternal.ext r) (max 0 (d - 0)) = K := by
    rw [sub_zero, max_eq_right hd0]
    change (Model.sysExternal epbsSchema (epbsFamily ep) V).selected r.1 (r.2.key, r.2.sel) d = _
    simp only [Model.sysExternal, hp]
    rfl
  have hcount := hout.2.2.2 0 le_rfl hη.le d hd0 hh (by
    dsimp only
    rw [hK]
    exact hne.map)
  change (if η ≤ 0 then _ else _) at hcount
  dsimp only at hcount
  rw [ite_eq_right hη.not_ge, hK] at hcount
  change (1 / 2 : ℚ) * _ < _ at hcount
  let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
  let R := (r.2.point.retain d).readyAt c d ∩ K
  let F := r.2.point.faultyAt d ∩ K
  have hops := EnvPoint.opponents_inter_lt_of_retain K
    (show d ≤ r.2.point.lookAhead (5 * r.1.ΔAC) d from
      le_min (le_add_of_nonneg_right (by positivity)) hh) hcount
  have hlt : F.card < R.card := (Finset.card_le_card (Finset.inter_subset_inter
    Finset.subset_union_right (Finset.Subset.refl K))).trans_lt hops
  have hdis : Disjoint R F := Finset.disjoint_left.mpr fun k hk hf =>
    (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).2.1 (Finset.mem_inter.mp hf).1
  have hsum : R.card + F.card ≤ K.card := by
    rw [← Finset.card_union_of_disjoint hdis]
    exact Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have h : 2 * F.card < K.card := by omega
  have hcard : F.card = ((r.2.sel (.c1 s)).filter (fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) d)).card := by
    dsimp only [F, K]
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.filter_map, Finset.card_map]
    congr 1
    apply Finset.filter_congr
    intro k _
    simp [EnvPoint.HonestAt]
  have hsel := (show r.2.ExecutionValid from hv).selValid (.c1 s)
  change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at hsel
  simpa only [hcard, K, Finset.card_map, hsel, min_comm ep.headSeats] using h

/-- Observe the tally's faults at `d`, but use the earlier HEAD duty's committee.
Readiness at `d` covers the whole catch-up interval needed to cast at `t`. -/
theorem outage_regular_committee_budget (hout : OutagePolicy r T b₀ b₁) (s : Nat) :
    let t := 4 * r.1.ΔAC * s + r.1.ΔAC
    let d := 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
    let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
    d ≤ r.2.horizon → (r.2.sel (.c1 s)).Nonempty → (r.2.point.faultyAt d ∩ K).card <
      ((r.2.point.retain d).readyAt (19 * r.1.ΔAC) t ∩ K).card := by
  classical
  intro t d K hd hne
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
  have hΔ := r.1.ΔAC_pos
  have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
  have hη : 24 * r.1.ΔAC + 1 ≤ η := by
    dsimp only [η]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hΔ.le, Int.add_one_le_iff.mpr hΔ]
  have htd : t ≤ d := by dsimp only [t, d]; linarith
  have hwin : max 0 (d - η) ≤ t := max_le (by dsimp only [t]; positivity) (by
    dsimp only [t, d]
    linarith)
  have hats := outage_vote_opponents_lt hout s d hd hne ⟨hwin, htd⟩
  dsimp only at hats
  have hF : (r.2.point.faultyAt d ∩ K).card <
      ((r.2.point.retain d).readyAt c d ∩ K).card :=
    (Finset.card_le_card (Finset.inter_subset_inter Finset.subset_union_right le_rfl)).trans_lt hats
  refine hF.trans_le (Finset.card_le_card (Finset.inter_subset_inter ?_ le_rfl))
  intro v hv
  simp only [EnvPoint.readyAt, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  refine ⟨hv.1, fun u hu hut => hv.2 u ?_ (hut.trans htd)⟩
  refine (max_le_max_left 0 ?_).trans hu
  have hc : η - 1 ≤ c := le_max_right _ _
  dsimp only [t, d]
  linarith

/-- Same-slot agreement through the stop uses only service through that stop. -/
theorem outage_origins_same_slot (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    (svc : ACServiceBefore r b₀) {s : Nat} {x z : Node}
    (hx : OriginBy r b₀ s x) (hz : OriginBy r b₀ s z) : CompatibleNodes r x z :=
  origins_same_slot clean svc (outage_optimistic_committee_budget clean.1 hout) hx hz

/-- Both kinds of bounded origin have a real honest supporting HEAD, which itself
lies at or before the selection event and therefore at or before the stop. -/
theorem outage_origin_supporter (hv : (epbsSystem ep V).Valid r)
    (hout : OutagePolicy r T b₀ b₁) (svc : ACServiceBefore r b₀)
    {s : Nat} {x : Node} (hx : OriginBy r b₀ s x) :
    ∃ w i k a, HonestHeadAt r w i k a ∧ evtTime r i ≤ b₀ ∧
      a.slot = s ∧ RunExtends r x a.target := by
  obtain ⟨y, j, p, hj, ht, hy, hx⟩ := originBy_iff.mp hx
  obtain ⟨e, he, ℓ, hℓ, hsel⟩ := slottedConfirmation_iff.mp hx
  rcases hsel with ⟨q, hq, hk, hs, hqsel⟩ | ⟨hs, U, hu, hopt⟩
  · obtain ⟨w, i, k, a, ha, _, hij, has, hext⟩ := regular_selection_supporter_emitted hv svc
      (outage_regular_committee_budget hout) he hℓ ((tallyDelta_eq e).symm ▸ hq) hk hqsel hy ht
    exact ⟨w, i, k, a, ha, (Family.evtTime_le_evtTime hv hij.le hj).trans ht, has.trans hs, hext⟩
  · obtain ⟨w, i, k, a, ha, _, hij, has, hext⟩ := optimistic_selection_supporter_emitted hv
      (outage_optimistic_committee_budget hv hout) hy he hℓ hu hs hopt
    exact ⟨w, i, k, a, ha, (Family.evtTime_le_evtTime hv hij hj).trans ht, has, hext⟩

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
