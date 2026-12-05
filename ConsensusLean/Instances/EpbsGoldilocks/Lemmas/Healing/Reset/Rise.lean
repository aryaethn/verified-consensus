module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Geo
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.FinalityPair
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.ClientSteps

public section

/-! # The reset rise

Pieces of the bounded reset: under a constant frame, honest proposals spaced by the FG
timeout rise one height per round until a report reaches `resetHeight + 1`, and a report
that high makes its reporter sign at that height (stock `HealingLeaves.lean`,
`HealingRounds.lean`, `HealingEdges.lean:exists_reset_within`). -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks

section Pending

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Goldilocks.Store P ACP}

/- The next two lemmas restate `Instances.Goldilocks` `FGStore/Client.lean`
(`pending_justified`, `finalityPair_justified`), which the ePBS lemma layers cannot import. -/

private theorem step_pending_just {gp : FG.FGParams} {σ σ' : FG.ChainState gp.n}
    {B : FG.FGBlock gp.n} (h : gp.stateTransition σ B = some σ') :
    ∀ p ∈ σ'.pending, p ∈ σ.pending ∨ p = (σ'.hj, σ'.J) := by
  obtain ⟨-, rfl⟩ := gp.stateTransition_eq_some.1 h
  obtain ⟨f, pr, t, he⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he]
  obtain ⟨F, hF, σ₁, rfl, -, hcase⟩ := gp.heightEvents_cases
    { σ with s := B.slot, L := B.root, fin := f, prog := pr, target := t }
  rcases hcase with ⟨-, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he'] <;> intro q hq
  · simp only [FG.ChainState.advance] at hq ⊢
    rcases List.mem_append.1 (List.mem_of_mem_drop hq) with hq | hq
    · exact Or.inl (List.mem_filter.1 hq).1
    · exact Or.inr (List.mem_singleton.1 hq)
  · exact Or.inl (List.mem_filter.1 hq).1
  · exact Or.inl (List.mem_filter.1 hq).1

private theorem pending_justified (hr : st.Reachable acp₀) {W : NodeBlock P ACP}
    (hW : W ∈ st.tree) :
    ∀ p ∈ (st.σ W.root).pending, ∃ B ∈ st.tree, (st.σ B.root).hj = p.1 ∧
      (st.σ B.root).J = p.2 := by
  have hA := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.2.2 W hW
  clear hW
  induction hA with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, hr.σ_genesis]
    intro p hp
    simp [FG.ChainState.init] at hp
  | @tail Y W' _ hYW ih =>
    obtain ⟨-, -, -, ht⟩ := hr.step_σ hYW.2.1 hYW.2.2
    intro p hp
    rcases step_pending_just ht p hp with hp | rfl
    · exact ih p hp
    · exact ⟨W', hYW.2.1, rfl, rfl⟩

private theorem finalityPair_justified (hr : st.Reachable acp₀) {W : NodeBlock P ACP}
    (hW : W ∈ st.tree) {Λ : FG.Record} {p : Nat × Nat}
    (hp : Λ.finalityPair (st.σ W.root) = some p) :
    ∃ B ∈ st.tree, (st.σ B.root).hj = p.1 ∧ (st.σ B.root).J = p.2 := by
  unfold FG.Record.finalityPair at hp
  split_ifs at hp
  · cases hp
    exact ⟨W, hW, rfl, rfl⟩
  · rcases FG.Record.foldl_newest_mem_or_initial hp with h' | h'
    · cases h'
    · exact pending_justified hr hW p (List.mem_filter.1 h').1

/-- A justification held in a store with safe held attestations is at most the store's
cached justified height (stock `HealingLeaves.lean:hj_ge_of_lock_at`). -/
theorem hj_le_cache_of_safe (hr : st.Reachable acp₀) {V : Set (Fin P.n)}
    (hV : Vᶜ.ncard < 2 * P.fg.q - P.n)
    (hsafe : ∀ a b, (∃ Y ∈ st.tree, a ∈ Y.fgPayload) → (∃ Y ∈ st.tree, b ∈ Y.fgPayload) →
      a.val ∈ V → ¬ FG.slashable a b)
    {B : NodeBlock P ACP} (hB : B ∈ st.tree) : (st.σ B.root).hj ≤ st.hj := by
  by_contra hlt
  have hlt' : st.hj < (st.σ B.root).h := by
    have := ProtocolBlocks.hj_lt_h hr hB
    omega
  obtain ⟨-, hcoh, -, hgen⟩ := Goldilocks.Store.accepted_tree _ _ _ _ hr
  have hFB := ProtocolBlocks.F_anc_of_hj_lt_of_safe hr hr hcoh subset_rfl subset_rfl hV hsafe
    hB hlt'
  obtain ⟨E, hE, hEr, hEB, -⟩ := ProtocolBlocks.J_entry_of_reachable hr hB
  have hEh := ProtocolBlocks.J_height_le hr hB hE hEr
  have hjm := (ProtocolBlocks.jMax_iff st).1 (ProtocolBlocks.jMax_of_reachable hr) B hB E hE hEr
  rcases Anc.total hcoh hFB hEB with hFE | hEF
  · have := hjm hFE
    omega
  · obtain ⟨hFm, -, hFJ, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hr
    have hFh := Healing.h_le_of_store_anc hr hFJ
    rcases ProtocolBlocks.J_self_entry hr with ⟨he, -⟩ | ⟨hEh', -⟩
    · rw [he] at hFJ
      have hFg := Anc.antisymm hcoh hFJ (hgen _ hFm)
      have := hjm (hFg ▸ hgen E hE)
      omega
    · rw [hEh'] at hFh
      have := Healing.h_le_of_store_anc hr hEF
      omega

end Pending

open FGProjection.RunCuts in
/-- **The finality pair of an honest signature is at most its signer's justified cache**, in
the store its attempt read: the pair is the justification of a held state, and held
attestations are safe for horizon-honest signers (stock `hj_ge_of_lock_at`). -/
theorem fin_le_hj_of_signAt (hclean : CleanRun r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    {y : V} {k : Nat} {a : FG.Att (Fintype.card V)} (hs : SignAt r y k a)
    (hy : r.2.point.HonestAt y (evtTime r k)) {h T : Nat} (hfin : a.fin = some (h, T)) :
    ∃ q < (eventLog r y k).length, h ≤ (fgBeforeCall r y k q).hj := by
  obtain ⟨q, hql, B, Λ', hatt⟩ := signAt_attest hs
  have hk : k < r.2.events.length := by obtain ⟨_, hk, _⟩ := hs; exact hk
  have hreach := reachable_fgBeforeCall (r := r) y k q
  obtain ⟨X, hX, hXr, -⟩ := ProtocolBlocks.source_entry hreach B
  unfold Store.attest at hatt
  rw [← hXr] at hatt
  obtain ⟨-, -, -, -, hfp, -⟩ := FG.Record.createAtt_some hatt
  rw [hfp] at hfin
  obtain ⟨C, hC, hCj, -⟩ := finalityPair_justified hreach hX hfin
  refine ⟨q, hql, ?_⟩
  refine le_trans (le_of_eq hCj.symm) (hj_le_cache_of_safe hreach (V :=
    {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}) ?_ ?_ hC)
  · change _ < 2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
    exact horizon_faults_below_intersection hfault
  · intro a b ha hb hav
    have hsub := fgBeforeCall_honestBlocks hclean.1 hk hy (p := q)
    have hheld : HonestBlocks r ⊆ HeldBlocks r :=
      fun _ ⟨y, i, _, _, _, _, _, h⟩ => mem_heldBlocks.mpr ⟨y, i, h⟩
    obtain ⟨Y, hY, haY⟩ := ha
    obtain ⟨Z, hZ, hbZ⟩ := hb
    exact held_atts_not_slashable r hclean.1 hheld ⟨Y, hsub hY, haY⟩ ⟨Z, hsub hZ, hbZ⟩ hav

/-- A report whose returned block is held at height at least `h` in the reporter's store
makes the reporter sign a row at height at least `h`, now or earlier: the row of the report's
entry, or the strictly higher row that wrote a refusing lock (stock
`HealingLeaves.lean:reset_of_high_report_within_from`). -/
theorem report_signs_at_height {y : V} {j p : Nat} {Φ : Frame (Fintype.card V)}
    {E : Beacon (Fintype.card V)} (hrep : ReportEntry r y j p Φ E)
    {R : NodeBlock (Family.params (Reads.atCut r y j)).toParams
      (epbsAC (Family.params (Reads.atCut r y j))).Payload}
    (hR : R ∈ (fgBeforeCall r y j p).tree) (hRE : eraseBlock R = E) {h : Nat}
    (hh : h ≤ ((fgBeforeCall r y j p).σ R.root).h) :
    ∃ k ≤ j, ∃ a, SignAt r y k a ∧ h ≤ a.h := by
  have hreach := reachable_fgBeforeCall (r := r) y j p
  obtain ⟨⟨X, -, hXr, -, hXh, -⟩, -⟩ :=
    Store.entry_state_of_source _ _ _ _ hreach R hR
  have hE : ((fgBeforeCall r y j p).σ ((fgBeforeCall r y j p).σ E.root).Th).h =
      ((fgBeforeCall r y j p).σ R.root).h := by
    rw [← hRE]
    change ((fgBeforeCall r y j p).σ ((fgBeforeCall r y j p).σ R.root).Th).h = _
    rw [← hXr, hXh]
  rcases report_row_or_higher hrep with ⟨k, hk, a, hs, hah, -⟩ | ⟨-, -, k, hk, a, hs, -, hlt⟩
  · exact ⟨k, hk, a, hs, by omega⟩
  · exact ⟨k, hk.le, a, hs, by omega⟩

/-- **A report above the reader's justified cache yields its row** (stock
`HealingLeaves.lean:row_or_high_of_report_at_from`, kind F): a refusing lock at the report's
height would name a justification at that height, not above the cache. -/
theorem report_row_of_above_hj (hclean : CleanRun r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    {y : V} {j p : Nat} {Φ : Frame (Fintype.card V)}
    {E : Beacon (Fintype.card V)} (hrep : ReportEntry r y j p Φ E)
    {R : NodeBlock (Family.params (Reads.atCut r y j)).toParams
      (epbsAC (Family.params (Reads.atCut r y j))).Payload}
    (hR : R ∈ (fgBeforeCall r y j p).tree) (hRE : eraseBlock R = E)
    (hy : r.2.point.HonestAt y (evtTime r j))
    (hlt : (fgBeforeCall r y j p).hj < ((fgBeforeCall r y j p).σ R.root).h) :
    ∃ k ≤ j, ∃ a, SignAt r y k a ∧ a.h = ((fgBeforeCall r y j p).σ R.root).h ∧
      a.T = ((fgBeforeCall r y j p).σ R.root).Th := by
  have hreach := reachable_fgBeforeCall (r := r) y j p
  obtain ⟨⟨X, -, hXr, -, hXh, hXT⟩, -⟩ :=
    Store.entry_state_of_source _ _ _ _ hreach R hR
  have hσe : (fgBeforeCall r y j p).σ ((fgBeforeCall r y j p).σ E.root).Th =
      (fgBeforeCall r y j p).σ X.root := by
    rw [← hRE, hXr]; rfl
  have hj : j < r.2.events.length := by
    obtain ⟨e, he, -⟩ := hrep
    exact (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  rcases report_row_or_higher hrep with ⟨k, hk, a, hs, hah, haT⟩ |
    ⟨T, -, k, hk, a, hs, hfin, -⟩
  · rw [hσe] at hah haT
    exact ⟨k, hk, a, hs, hah.trans hXh, haT.trans hXT⟩
  · exfalso
    rw [hσe] at hfin
    have hkj : evtTime r k ≤ evtTime r j :=
      ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hclean.1).cutTime_mono (k + 1)
        (j + 1) (by omega) hj
    obtain ⟨q, -, hq⟩ := fin_le_hj_of_signAt hclean hfault hs
      (fun hf => hy (r.2.faultyAt_mono hkj hf)) hfin
    have := hj_le_fgBeforeCall_of_lt (r := r) y hk q p
    omega

/-- **A report at the reset height plus one forces the reset by the report** (stock
`HealingRounds.lean:reset_of_high_proposal_within_of_healing`, leaf 6): its reporter signs at
height above the snapshot, and the first such honest signature is after the snapshot. -/
theorem reset_of_high_report (hv : (epbsSystem ep V).Valid r) {g : Time}
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    (hcut : resetCut r g ≤ r.2.horizon) {y : V} {j p : Nat} {Φ : Frame (Fintype.card V)}
    {E : Beacon (Fintype.card V)} (hrep : ReportEntry r y j p Φ E)
    {R : NodeBlock (Family.params (Reads.atCut r y j)).toParams
      (epbsAC (Family.params (Reads.atCut r y j))).Payload}
    (hR : R ∈ (fgBeforeCall r y j p).tree) (hRE : eraseBlock R = E)
    (hh : resetHeight r g + 1 ≤ ((fgBeforeCall r y j p).σ R.root).h)
    (hy : r.2.point.HonestAt y (max (resetCut r g) (evtTime r j))) :
    ∃ a, IsReset r g a ∧ resetCut r g < a ∧ a ≤ evtTime r j := by
  obtain ⟨k, hk, a, hs, hah⟩ := report_signs_at_height hrep hR hRE hh
  have hj : j < r.2.events.length := by
    obtain ⟨e, he, -⟩ := hrep
    exact (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hkj : evtTime r k ≤ evtTime r j :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono (k + 1) (j + 1)
      (by omega) hj
  exact exists_after_snapshot_reset_of_high hv hfault hcut
    ⟨y, k, a, fun hf => hy (r.2.faultyAt_mono (max_le_max le_rfl hkj) hf), hs, by omega, hkj⟩

/-- **Exact pairing of a report.** For an arbitrary logged report entry returning `E` and any
raw block `R` of its frame with `eraseBlock R = E`, compared by root in the store the report
reads: the next log entry is the attest call on `E`, and the reporter has signed the row
`(h, T_h)` of `R`'s state now or earlier, or it refused under a lock at that height naming
another target, written by its own earlier strictly higher signature with that finality
pair. -/
theorem report_pair_at_held {y : V} {j p : Nat} {Φ : Frame (Fintype.card V)}
    {E : Beacon (Fintype.card V)} (hrep : ReportEntry r y j p Φ E)
    {R : NodeBlock (Family.params (Reads.atCut r y j)).toParams
      (epbsAC (Family.params (Reads.atCut r y j))).Payload}
    (hR : R ∈ Φ.tree) (hRE : eraseBlock R = E) :
    let st := fgBeforeCall r y j p
    R ∈ st.tree ∧ Φ = st.toFrame ∧
    (∃ e opt, (eventLog r y j)[p + 1]? = some e ∧ e.cut = .fg (.attest E opt)) ∧
    ((∃ k ≤ j, ∃ a, SignAt r y k a ∧ a.h = (st.σ R.root).h ∧ a.T = (st.σ R.root).Th) ∨
      ∃ T, T ≠ (st.σ R.root).Th ∧ ∃ k < j, ∃ a, SignAt r y k a ∧
        a.fin = some ((st.σ R.root).h, T) ∧ (st.σ R.root).h < a.h) := by
  intro st
  have hreach := reachable_fgBeforeCall (r := r) y j p
  have hrep' := hrep
  obtain ⟨e₀, he₀, ℓ, hc₀, hcall, hΦ, -⟩ := hrep'
  have hΦst : Φ = st.toFrame := hΦ.symm.trans (report_frame_eq_replay he₀ hc₀ hcall)
  have hRst : R ∈ st.tree := by
    rw [hΦst, Store.toFrame_tree] at hR
    exact hR.1
  obtain ⟨e, opt, he, hc, -⟩ := report_attest_pair hrep
  obtain ⟨⟨X, -, hXr, -, hXh, hXT⟩, -⟩ := Store.entry_state_of_source _ _ _ _ hreach R hRst
  have hσe : st.σ (st.σ E.root).Th = st.σ X.root := by
    rw [← hRE, hXr]; rfl
  have hEh : (st.σ (st.σ E.root).Th).h = (st.σ R.root).h := by rw [hσe, hXh]
  have hET : (st.σ (st.σ E.root).Th).Th = (st.σ R.root).Th := by rw [hσe, hXT]
  refine ⟨hRst, hΦst, ⟨e, opt, he, hc⟩, ?_⟩
  have hpair := report_row_or_higher hrep
  change (∃ k ≤ j, ∃ a, SignAt r y k a ∧ a.h = (st.σ (st.σ E.root).Th).h ∧
      a.T = (st.σ (st.σ E.root).Th).Th) ∨
    ∃ T, T ≠ (st.σ (st.σ E.root).Th).Th ∧ ∃ k < j, ∃ a, SignAt r y k a ∧
      a.fin = some ((st.σ (st.σ E.root).Th).h, T) ∧ (st.σ (st.σ E.root).Th).h < a.h at hpair
  rw [hEh, hET] at hpair
  exact hpair

end Consensus.EpbsGoldilocks

end
