module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CacheQuorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Anchored frames in a sleepy run

`anchoredFrames_of_sleepy` proves `AnchoredFrames` (Milestones/Statements/Sleepy) for every
sleepy run:

* the finalized and justified blocks of an honest cut are genesis or below a confirmation of an
  honest node before the cut: their cache quorum has a horizon-honest row (fewer than half the
  validators are faulty at the horizon), released before the cut, whose attest-time state holds a
  fast lock above the row's entry, and that lock is anchored (`tickPre_locks_anchored`);
* a store block compatible with every confirmation before the cut is finalized or in the viable
  tree: every honest row is compatible with it (`compatible_of_attestation_before_cast`), so its
  line is viable (`ProtocolBlocks.mem_viableTree_of_line`), as `anchoredCallFrames_of_sleepy`
  does at a call's pre-call store. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

omit [Fintype V] [DecidableEq V] in
private theorem exists_mem_of_ncard_compl_lt' {n k : Nat} {S : Finset (Fin n)} {W : Set (Fin n)}
    (hS : k ≤ S.card) (hW : Wᶜ.ncard < k) : ∃ v ∈ S, v ∈ W := by
  by_contra! h
  have := Set.ncard_le_ncard (s := (S : Set (Fin n))) (t := Wᶜ) h
  rw [Set.ncard_coe_finset] at this
  omega

/-- Fewer validators than a quorum are faulty at the horizon of a sleepy run. -/
private theorem sleepy_quorum_honest (sleepy : SleepyRun r) {y : V} (i : Nat) :
    {k : Fin (Fintype.card V) | r.2.point.HonestAt (r.2.key k) r.2.horizon}ᶜ.ncard <
      (Family.params (Reads.atCut r y i)).toParams.fg.q := by
  have hv := sleepy.1.1
  have he : {k : Fin (Fintype.card V) | r.2.point.HonestAt (r.2.key k) r.2.horizon}ᶜ =
      r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
    ext k
    simp [EnvPoint.HonestAt]
  rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
  · have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have h0 := laws.cutTime_zero ▸ (laws.cutTime_mono 0 0 le_rfl (Nat.zero_le _)).trans
      (laws.cutTime_le_horizon 0 (Nat.zero_le _))
    have := sleepy_faults_half sleepy h0
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  · rw [r.2.key.surjective.range_eq]
    exact Set.subset_univ _

/-- **The cache blocks of an honest cut are anchored** in a sleepy run: the finalized or
justified block `X` is genesis, or below a confirmation of an honest node before the cut. -/
theorem sleepy_cache_anchored (sleepy : SleepyRun r) {v : V} {i : Nat} (hi : HonestCut r v i)
    {X : Beacon (Fintype.card V)}
    (hX : X = (Reads.atCut r v i).node.fg.J ∨ X = (Reads.atCut r v i).node.fg.F) :
    Anchored r i ⟨X.root, .pending⟩ := by
  have clean := sleepy.1
  have hv := clean.1
  by_cases hg : X.root = ep.genesisRoot
  · exact Or.inl (congrArg (fun x => (⟨x, .pending⟩ : Node)) hg)
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hXmem : X ∈ ({(Reads.atCut r v i).node.fg.J, (Reads.atCut r v i).node.fg.F} :
      Set (Beacon (Fintype.card V))) := by
    rcases hX with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases ProtocolBlocks.cache_quorum hr X hXmem with hg' | ⟨Q, hQ, rows⟩
  · exact (hg hg').elim
  obtain ⟨k, hk, hon⟩ := exists_mem_of_ncard_compl_lt' hQ
    (sleepy_quorum_honest sleepy (y := v) i)
  obtain ⟨Z, hZ, a, ha, hak, hT⟩ := rows k hk
  have hon' : r.2.point.HonestAt (r.2.key a.val) r.2.horizon := hak ▸ hon
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨j, hj, t, o, hs, ho, hm⟩ := held_att_released hv hn hZ ha hon'
  obtain ⟨pre, post, hds, he, hw, l, hl, -, -, E, hE, hEr, -, Y, hY, hYr, hEY⟩ :=
    attest_source_lock r hs ho hm
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hcut : HonestCut r (r.2.key a.val) (j + 1) :=
    ⟨hj.trans_le hi.1, fun hf => hon' (r.2.point.faultyAt_mono
      (laws.cutTime_le_horizon (j + 1) (hj.trans_le hi.1)) hf)⟩
  have hsub : (Family.tickPre r (r.2.key a.val) j t pre).1.st.node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks hv hcut.1 hcut.2
      (tickPre_store_sub hv he hw hds h)
  have hCB := honestChildBinds_iff.mpr (honestChildBinds_of_run hv clean.2)
  have hEl := runExtends_pending_of_anc hCB (hsub hE) (Goldilocks.Anc.mono hsub hEY)
    l.target.status
  rw [hEr, hT, hYr] at hEl
  rcases tickPre_locks_anchored hv hcut he hw hds hl with hlG | ⟨c, hc, hlc⟩
  · -- the exact PENDING genesis node has no incoming refined edge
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

/-- **The finalized line at an honest cut of a sleepy run**: a store block compatible with every
confirmation before the cut is finalized or in the viable tree (`anchoredCallFrames_of_sleepy` at
the cut's store). -/
theorem sleepy_cut_viable (sleepy : SleepyRun r) {y : V} {i : Nat} (hi : HonestCut r y i) :
    let st := (Reads.atCut r y i).node.fg
    let Φ := st.toFrame
    ∀ B ∈ Φ.tree, (∀ x, EventWithin r i x → CompatibleNodes r ⟨B.root, .pending⟩ x) →
      B ∈ Φ.viableTree Φ.tree := by
  intro st Φ B hB hP
  obtain ⟨hBt, hFB⟩ : B ∈ st.tree ∧ st.Anc st.F B := hB
  have hv := sleepy.1.1
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hHon : st.tree ⊆ HonestBlocks r := store_subset_honestBlocks hv hi.1 hi.2
  have hHeld : st.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => honestBlocks_subset_held (hHon h)
  have hcoh := heldBlocks_coherent hv sleepy.1.2
  have hg := genesis_le_store hv hi hBt
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  obtain ⟨_, hFB', W, _, hW, hBW⟩ := ProtocolBlocks.mem_viableTree_of_line hr
    (sleepy_quorum_honest sleepy i) 0 (Pb := B)
    (fun Y hY row hrow hrowH _ E hE hEr => by
      obtain ⟨j, hj, t, o, hs, ho, hm⟩ := held_att_released hv hn hY hrow hrowH
      have hcmp := rootsComparable_of_nodesComparable hv sleepy.1.2 ⟨B, hHon hBt, rfl⟩
        ⟨E, hHon hE, hEr⟩ (nodesComparable_iff.mpr
          (compatible_of_attestation_before_cast sleepy.1 hP hg hs ho hm hj hrowH))
      rcases rootsComparable_iff.mp hcmp B (hHeld hBt) rfl E (hHeld hE) hEr with h | h
      · exact Or.inr (storeAnc_of_held_anc hcoh hr hHeld h hE)
      · exact Or.inl (storeAnc_of_held_anc hcoh hr hHeld h hBt))
    hBt hFB .refl (Goldilocks.Store.entry_input hr B.root).1
  exact ⟨⟨hBt, hFB⟩, hFB', W, ⟨hW.1, hW.2.1⟩, hW, hBW⟩

/-- **Anchored frames in a sleepy run** (the `frames` field of `SleepyLayer1`). -/
theorem anchoredFrames_of_sleepy (sleepy : SleepyRun r) : AnchoredFrames r := by
  intro y i hi
  exact ⟨sleepy_cache_anchored sleepy hi (Or.inr rfl), sleepy_cache_anchored sleepy hi (Or.inl rfl),
    fun _ B hB hP => Or.inr (sleepy_cut_viable sleepy hi B hB hP)⟩

end Consensus.EpbsGoldilocks

end
