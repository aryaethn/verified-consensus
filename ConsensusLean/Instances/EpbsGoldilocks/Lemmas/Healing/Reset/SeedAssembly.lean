module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.AcceptTime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The fixed anchor's seed height

Assembles `FinalAnchorSeed` from the report cover and crossed-parent suppliers, the opening
unanimity and old-origin suppliers, healed ancestry, and the high-target cover. Every honest
validator reports at the opening's close; under the cover each report either crosses (and the
anchor's parent is already high) or yields a row for the opening's entry, served to the
anchor's proposer before its proposal. -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks

/-- The last restart before a cut is an actual restart event at or before it. -/
theorem lastRestart_spec {y : V} {k : Nat} {w : Time} (h : lastRestart r y k = some w) :
    ∃ j ≤ k, RestartAt r y j ∧ evtTime r j = w := by
  classical
  unfold lastRestart at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_getLast? hj
  rw [List.mem_filter, List.mem_range, decide_eq_true_iff] at hm
  exact ⟨j, by omega, hm.2, rfl⟩

/-- With no honest restart after GST through `z`, a deadline from a time after GST is that
time plus the delay. -/
theorem deadline_le_of_restarts (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hrest : ∀ y k, r.2.point.HonestAt y (evtTime r k) → RestartAt r y k → evtTime r k ≤ z →
      evtTime r k ≤ max g 0)
    {y : V} {i : Nat} (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    (hiz : evtTime r i ≤ z) {τ δ : Time} (hτ : max g 0 ≤ τ) :
    deadline r y i τ δ ≤ τ + δ := by
  unfold deadline
  cases hw : lastRestart r y i with
  | none => exact le_rfl
  | some w =>
    obtain ⟨j, hj, hres, rfl⟩ := lastRestart_spec hw
    have hji : evtTime r j ≤ evtTime r i :=
      ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono (j + 1) (i + 1)
        (by omega) hi
    have hyj : r.2.point.HonestAt y (evtTime r j) := fun hf => hy (r.2.faultyAt_mono hji hf)
    have := hrest y j hyj hres (hji.trans hiz)
    simp only [Option.elim]
    rw [max_eq_left (this.trans hτ)]

/-- Honest blocks form a coherent tree in a clean run. -/
theorem honestBlocks_coherent (hclean : CleanRun r) : Coherent (HonestBlocks r) :=
  FGProjection.RunCuts.held_coherent r hclean.1 hclean.2
    fun _ ⟨y, i, _, _, _, _, _, h⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, i, h⟩

open scoped Classical in
/-- Healthy's fault bound leaves an FG quorum of validators honest through the horizon. -/
theorem horizon_honest_quorum {g : Time}
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r) :
    (2 * Fintype.card V + 2) / 3 ≤
      (Finset.univ.filter fun v => r.2.point.HonestAt (r.2.key v) r.2.horizon).card := by
  have hf : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V := hh.2.1.1
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  have hcard : (Finset.univ.filter fun v => r.2.point.HonestAt (r.2.key v) r.2.horizon).card =
      H.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [H]
  have he : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
    ext k
    simp [H, EnvPoint.HonestAt]
  have hc : Hᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hn : H.ncard + Hᶜ.ncard = Fintype.card V := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hb : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
      linarith only [hf])
  rw [hcard]
  omega


open Goldilocks in
/-- A logged signature carries its signer's own validator index. -/
theorem signAt_val {v : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hs : SignAt r (r.2.key v) k a) : a.val = v := by
  obtain ⟨q, -, B, Λ', hatt⟩ := signAt_attest hs
  unfold Store.attest at hatt
  obtain ⟨hval, -⟩ := FG.Record.createAtt_some hatt
  have hn : 0 < (Model.pubOf r.1).n := Fin.pos v
  rw [hval]
  change (r.2.stateBefore k (r.2.key v)).st.key = v
  rw [FGProjection.RunCuts.key_stateBefore r.2 hn]
  exact r.2.key.symm_apply_apply v

open Goldilocks in
/-- **The post-drain opening seeds the fixed anchor** at the reset height plus two, from the
report cover, the crossed-parent transfer, the opening's HEAD unanimity and old reset origin
(given as their bodies), healed ancestry and the high-target cover of the opening's line. -/
theorem finalAnchorSeed_of_suppliers {g a z : Time}
    (cover : FinalAnchorReportCover r g a z) (cross : FinalCrossedParent r g a z)
    (unan : ∀ i Q, HealthyRun r g → DrainedAt ep r g a Q.slot z → HonestProposal r i Q →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot → slotStart r Q.slot ≤ z →
      ∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
        e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
        v.slot = Q.slot → evtTime r k ≤ z → v.target = ⟨Q.root, .pending⟩)
    (origin : ∀ i Q, HealthyRun r g → DrainedAt ep r g a Q.slot z → HonestProposal r i Q →
      Q ∈ HonestBlocks r →
      (∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
        e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
        v.slot = Q.slot → evtTime r k ≤ z → v.target = ⟨Q.root, .pending⟩) →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot → slotStart r Q.slot + r.1.ΔAC ≤ z →
      ∀ x k att O, r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) →
        SignAt r x k att → evtTime r k = a → evtTime r k < slotStart r Q.slot →
        O ∈ (Reads.atCut r x (k + 1)).node.fg.tree → O.root = att.T →
        ((Reads.atCut r x (k + 1)).node.fg.σ O.root).h = resetHeight r g + 1 →
        Goldilocks.Anc (HonestBlocks r) O Q ∧
        ∀ y j, HonestCut r y j → r.2.cutTime j ≤ z → Q ∈ (Reads.atCut r y j).node.fg.tree →
          resetHeight r g + 1 ≤ ((Reads.atCut r y j).node.fg.σ Q.root).h)
    (heal : ∀ u, DrainedAt ep r g a u z → HealedFrom r u z)
    (hT : ∀ j Q, HealthyRun r g → DrainedAt ep r g a Q.slot z → HonestProposal r j Q →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot → slotStart r Q.slot + 6 * r.1.ΔAC ≤ z →
      ∀ K ≤ r.2.events.length, r.2.cutTime K ≤ slotStart r Q.slot + 6 * r.1.ΔAC →
        HighTargetsOnLine r (resetHeight r g) Q K) :
    FinalAnchorSeed r g a z := by
  rw [finalAnchorSeed_iff]
  intro j Q i B run hQdr hQ hpos hready hB hgap hBz y haccept
  have hv := run.1.1
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hfg2 := ep.two_le_fgSlots
  obtain ⟨hfgT, -, hhealthy, ⟨hnet, hreset, -, -, -, hrest⟩, hdrain, hzh⟩ := id hQdr
  have hmono {u w : Nat} (h : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by linarith only [hΔ])
  have hQB : Q.slot < B.slot := by omega
  have hBpos : 0 < B.slot := by omega
  have hti : evtTime r i = slotStart r B.slot := by
    simp [evtTime, Model.Run.cutTime, hB.1.1, Model.Event.time, slotStart]
  have hil : i < r.2.events.length := haccept.1
  have hQ2 : slotStart r (Q.slot + 2) ≤ slotStart r B.slot := hmono (by omega)
  have hstep2 : slotStart r (Q.slot + 2) = slotStart r Q.slot + 8 * r.1.ΔAC := by
    simp only [slotStart]; push_cast; ring
  have hstep1 : slotStart r (Q.slot + 1) = slotStart r Q.slot + 4 * r.1.ΔAC := by
    simp only [slotStart]; push_cast; ring
  have hBz' : slotStart r B.slot ≤ z := by linarith only [hBz, hΔ]
  have hyi : r.2.point.HonestAt y (evtTime r i) := fun hf =>
    hB.2 (r.2.faultyAt_mono (by rw [hti]; linarith only [hΔ]) hf)
  have hiz : evtTime r i ≤ z := hti ▸ hBz'
  have hevt0 {k : Nat} (hk : k < r.2.events.length) : 0 ≤ evtTime r k :=
    laws.cutTime_mono 0 (k + 1) (Nat.zero_le _) hk
  have hevt {k k' : Nat} (h : k ≤ k') (hk' : k' < r.2.events.length) :
      evtTime r k ≤ evtTime r k' := laws.cutTime_mono (k + 1) (k' + 1) (by omega) hk'
  -- the anchor's parent, in the store before its proposal
  obtain ⟨pp, Pr, hpar, hPr, hfinal⟩ :=
    anchor_height_of_parent_rows (resetHeight r g) hB.1 hBpos haccept
  apply hfinal
  set st := fgBeforeCall r y i pp with hst
  have hreach := reachable_fgBeforeCall (r := r) y i pp
  have hsubHB : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hil hyi
  have hcoh := honestBlocks_coherent run.1
  have hPrHB := hsubHB hPr
  -- the opening is below the parent
  have hQPr : Goldilocks.Anc (HonestBlocks r) Q Pr := by
    have hQBa : Goldilocks.Anc (HonestBlocks r) Q B :=
      heal Q.slot hQdr j i Q B hQ hB le_rfl hQB hBz
    rcases Relation.ReflTransGen.cases_tail hQBa with h | ⟨Z, hQZ, hZB⟩
    · subst h; omega
    · obtain rfl : Z = Pr :=
        hcoh.1 hZB.1 hPrHB (Option.some.inj (hZB.2.2.symm.trans hpar))
      exact hQZ
  have hQPr' : st.Anc Q Pr := ProtocolBlocks.anc_of_anc_universe hreach hcoh hsubHB hQPr hPr
  have hQst : Q ∈ st.tree := by
    rcases Relation.ReflTransGen.cases_head hQPr' with h | ⟨Z, hQZ, -⟩
    · exact h ▸ hPr
    · exact hQZ.1
  have hQHB := hsubHB hQst
  -- the old reset origin bounds the opening's height in every honest store holding it
  have hQz : slotStart r Q.slot ≤ z := by linarith only [hQ2, hstep2, hBz', hΔ]
  have hU := unan j Q run hQdr hQ hready hQz
  obtain ⟨x0, k0, att0, O, hx0, hs0, hk0, hatt0, hO, hOr, hOh⟩ := reset_seed_at_signature hreset
  have hk0l : k0 < r.2.events.length := by obtain ⟨_, hk, _⟩ := hs0; exact hk
  have haQ : a < slotStart r Q.slot :=
    (slotStart_drain_bounds (hk0 ▸ hevt0 hk0l)).1.trans_le (hmono hdrain)
  obtain ⟨-, horig⟩ := origin j Q run hQdr hQ hQHB hU hready
    (by linarith only [hQ2, hstep2, hBz', hΔ])
    x0 k0 att0 O hx0 hs0 hk0 (hk0 ▸ haQ) hO hOr (hOh.trans hatt0)
  have hQh : ∀ x k p, k < r.2.events.length → r.2.point.HonestAt x (evtTime r k) →
      evtTime r k ≤ z → Q ∈ (fgBeforeCall r x k p).tree →
      resetHeight r g + 1 ≤ ((fgBeforeCall r x k p).σ Q.root).h := by
    intro x k p hk hx hkz hQx
    obtain ⟨hsub, hσ⟩ := fgBeforeCall_sub_atCut (r := r) (y := x) (q := p) (Nat.lt_succ_self k)
    rw [← hσ Q hQx]
    exact horig x (k + 1) ⟨hk, hx⟩ hkz (hsub hQx)
  have hQhst : resetHeight r g + 1 ≤ (st.σ Q.root).h := hQh y i pp hil hyi hiz hQst
  have hle : (st.σ Q.root).h ≤ (st.σ Pr.root).h := Healing.h_le_of_store_anc hreach hQPr'
  by_cases hhigh : resetHeight r g + 2 ≤ (st.σ Pr.root).h
  · exact Or.inl hhigh
  right
  have hQPrh : (st.σ Pr.root).h = (st.σ Q.root).h := by omega
  have hTh := Healing.Th_eq_of_anc hreach hQPr' hQPrh
  have hThS : (st.σ Pr.root).ThSlot = (st.σ Q.root).ThSlot :=
    ProtocolBlocks.ThSlot_eq_of_anc hreach hQPr' hQPrh
  have hThQ : (st.σ Q.root).ThSlot ≤ Q.slot := ProtocolBlocks.ThSlot_le_slot hreach hQst
  refine ⟨by omega, by omega, ?_⟩
  -- a crossing report would have already raised the anchor's parent
  have hcrossTime : ∀ k, evtTime r k ≤ slotStart r (Q.slot + 1) + 2 * r.1.ΔAC →
      evtTime r k + r.1.ΔAC ≤ slotStart r B.slot := fun k hk => by
    linarith only [hk, hstep1, hstep2, hQ2, hΔ]
  have nocross : ∀ x k p Φ E C, r.2.point.HonestAt x (evtTime r k) →
      ReportEntry r x k p Φ E → C ∈ Φ.tree → eraseBlock C = E →
      C ∈ (fgBeforeCall r x k p).tree → slotStart r Q.slot ≤ evtTime r k →
      evtTime r k ≤ slotStart r (Q.slot + 1) + 2 * r.1.ΔAC →
      resetHeight r g + 1 < ((fgBeforeCall r x k p).σ C.root).h → False := by
    intro x k p Φ E C hx hrep hC hCE hCx hlo hhi hlt
    obtain ⟨P, hP, hBP, -, hall⟩ := (finalCrossedParent_iff r g a z).mp cross Q.slot x k p Φ E C
      (resetHeight r g + 1) i B run hQdr hx hrep hC hCE hCx hlo hlt hB (hcrossTime k hhi) hBz'
    obtain rfl : P = Pr := hcoh.1 hP hPrHB (Option.some.inj (hBP.symm.trans hpar))
    obtain ⟨hsub, hσ⟩ := fgBeforeCall_sub_atCut (r := r) (y := y) (q := pp) (Nat.lt_succ_self i)
    have := hall y (i + 1) (evtTime r i) hil (hevt0 hil) (fun n hn => hevt (by omega) hil) hyi
      (hsub hPr)
    rw [hσ P hPr] at this
    exact hhigh (by change resetHeight r g + 2 ≤ ((fgBeforeCall r y i pp).σ P.root).h; omega)
  -- rows: every horizon-honest validator's report at the opening's close
  have hQg : Q.root ≠ ep.genesisRoot := by
    intro h
    have hg := ProtocolBlocks.genesis_mem hreach
    have := (Store.accepted_tree _ _ _ st hreach).2.1.1 hQst hg (h.trans rfl)
    have h0 : Q.slot = 0 := by rw [this]; rfl
    omega
  classical
  refine ⟨Finset.univ.filter fun v => r.2.point.HonestAt (r.2.key v) r.2.horizon, ?_, ?_⟩
  · change (2 * Fintype.card V + 2) / 3 ≤ _
    convert horizon_honest_quorum run.2.2
  intro v hvS
  rw [Finset.mem_filter] at hvS
  have hxh : r.2.point.HonestAt (r.2.key v) r.2.horizon := hvS.2
  have htcz : slotStart r (Q.slot + 1) + 2 * r.1.ΔAC ≤ z := by
    linarith only [hstep1, hstep2, hQ2, hBz', hΔ]
  have hxc : r.2.point.HonestAt (r.2.key v) (slotStart r (Q.slot + 1) + 2 * r.1.ΔAC) :=
    fun hf => hxh (r.2.faultyAt_mono (htcz.trans hzh) hf)
  obtain ⟨j', q, -, e, ℓ, hev, -, he, ho, hc, hcall, -, hfr, -, -⟩ :=
    CallLog.exists_healthy_close_attest run (s := Q.slot) (by linarith only [hready, hΔ])
      (htcz.trans hzh) hxc
  have hj'l : j' < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have htj' : evtTime r j' = slotStart r (Q.slot + 1) + 2 * r.1.ΔAC := by
    simp [evtTime, Model.Run.cutTime, hev, Model.Event.time]
  have hxj' : r.2.point.HonestAt (r.2.key v) (evtTime r j') := htj' ▸ hxc
  rcases (finalAnchorReportCover_iff r g a z).mp cover j Q run hQ hpos hQg hQHB hQdr hready hU
      (r.2.key v) j' q e ℓ hj'l htj' (htj' ▸ htcz) hxj' he ho hc hcall with
    ⟨-, -, E, R, hrep, hR, hRE, hQR⟩ |
      ⟨x', k, p, Φ, E, C, hkj, hx', hrep, hC, hCE, hQx', hCx', -, hlt⟩
  swap
  · -- an earlier crossing report
    exfalso
    have hkl : k < r.2.events.length := by
      obtain ⟨e', he', -⟩ := hrep
      exact (isCall_of_log_index (List.getElem?_eq_some_iff.mp he').1).1
    have hkj' : evtTime r k ≤ evtTime r j' := by
      rcases hkj with h | ⟨-, h | ⟨rfl, -⟩⟩
      · exact hevt h.le hj'l
      · exact hevt h.le hj'l
      · exact le_rfl
    have hxk : r.2.point.HonestAt x' (evtTime r k) := fun hf => hx' (r.2.faultyAt_mono
      (le_max_right _ _) hf)
    have := hQh x' k p hkl hxk (hkj'.trans (htj' ▸ htcz)) hQx'
    exact nocross x' k p Φ E C hxk hrep hC hCE hCx'
      (slotStart_le_of_held hv hkl hQx') (htj' ▸ hkj') (by omega)
  -- the report extends the opening; it is at the opening's height
  set st' := fgBeforeCall r (r.2.key v) j' q with hst'
  have hreach' := reachable_fgBeforeCall (r := r) (r.2.key v) j' q
  have hsub' : st'.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hj'l hxj'
  have hRst : R ∈ st'.tree := by
    rw [hfr, Store.toFrame_tree] at hR
    exact hR.1
  have hQR' : st'.Anc Q R := ProtocolBlocks.anc_of_anc_universe hreach' hcoh hsub' hQR hRst
  have hQst' : Q ∈ st'.tree := by
    rcases Relation.ReflTransGen.cases_head hQR' with h | ⟨Z, hQZ, -⟩
    · exact h ▸ hRst
    · exact hQZ.1
  have hσQ : st'.σ Q.root = st.σ Q.root :=
    ProtocolBlocks.σ_eq_of_mem hreach' hreach hcoh.1 hsub' hsubHB hQst' hQst
  have hQR_le : (st'.σ Q.root).h ≤ (st'.σ R.root).h := Healing.h_le_of_store_anc hreach' hQR'
  have hRh : (st'.σ R.root).h = (st'.σ Q.root).h := by
    by_contra hne
    have := hQh (r.2.key v) j' q hj'l hxj' (htj' ▸ htcz) hQst'
    exact nocross (r.2.key v) j' q ℓ.frame E R hxj' hrep hR hRE hRst
      (slotStart_le_of_held hv hj'l hQst') htj'.le (by
        change resetHeight r g + 1 < (st'.σ R.root).h
        change resetHeight r g + 1 ≤ (st'.σ Q.root).h at this
        omega)
  obtain ⟨⟨X, hX, hXr, hXQ, hXh, hXT⟩, -⟩ :=
    Store.entry_state_of_source _ _ _ st' hreach' Q hQst'
  have hEr : (st'.σ E.root).Th = X.root := by
    rw [← hRE]
    change (st'.σ R.root).Th = X.root
    rw [Healing.Th_eq_of_anc hreach' hQR' hRh, hXr]
  have hσeh : (st'.σ (st'.σ E.root).Th).h = (st.σ Pr.root).h := by
    rw [hEr, hXh, hσQ]; exact hQPrh.symm
  have hσeT : (st'.σ (st'.σ E.root).Th).Th = (st.σ Pr.root).Th := by
    rw [hEr, hXT, hσQ]; exact hTh.symm
  rcases report_row_or_higher hrep with ⟨k, hk, a', hs, hah, haT⟩ |
    ⟨T, hTne, k, hk, a', hs, hfin, hlt⟩
  · -- the row, served to the anchor's proposer before its proposal
    have hkl : k < r.2.events.length := by obtain ⟨_, hk, _⟩ := hs; exact hk
    have hxk : r.2.point.HonestAt (r.2.key v) (evtTime r k) := fun hf =>
      hxj' (r.2.faultyAt_mono (hevt hk hj'l) hf)
    have hcallB : IsCall r y i :=
      ⟨hil, by obtain ⟨-, e, he, -⟩ := haccept; exact List.ne_nil_of_mem he⟩
    have hτ : max g 0 ≤ max (evtTime r k) g :=
      max_le (le_max_right _ _) ((hevt0 hkl).trans (le_max_left _ _))
    have hdl := deadline_le_of_restarts hv hrest hil hyi hiz (δ := r.1.ΔFG) hτ
    have hτc : max (evtTime r k) g ≤ slotStart r (Q.slot + 1) + 2 * r.1.ΔAC :=
      max_le (htj' ▸ hevt hk hj'l) (by linarith only [le_max_left g 0, hready, hstep1, hΔ])
    have hFG : r.1.ΔFG ≤ ((4 * ep.fgSlots - 6 : ℕ) : Time) * r.1.ΔAC := hhealthy.2.2.1
    rw [Nat.cast_sub (by omega : 6 ≤ 4 * ep.fgSlots)] at hFG
    push_cast at hFG
    have hfT : (ep.fgSlots : Time) ≤ ep.timeout := by exact_mod_cast hfgT
    have hgapT : (Q.slot : Time) + ep.timeout ≤ B.slot := by exact_mod_cast hgap
    have h1 : 4 * r.1.ΔAC * ((Q.slot : Time) + ep.timeout) ≤ 4 * r.1.ΔAC * B.slot :=
      mul_le_mul_of_nonneg_left hgapT (by linarith only [hΔ])
    have h2 : r.1.ΔAC * (ep.fgSlots : Time) ≤ r.1.ΔAC * ep.timeout :=
      mul_le_mul_of_nonneg_left hfT hΔ.le
    have hBs : slotStart r B.slot = 4 * r.1.ΔAC * B.slot := rfl
    have hQs : slotStart r Q.slot = 4 * r.1.ΔAC * Q.slot := rfl
    have hd : deadline r y i (max (evtTime r k) g) r.1.ΔFG ≤ evtTime r i := by
      rw [hti]
      linarith only [hdl, hτc, hFG, h1, h2, hstep1, hBs, hQs]
    obtain ⟨k'', hk'', hproc⟩ := served_row_processed hnet hxk hs hyi hcallB hiz hd
    exact ⟨a', k'', signAt_val hs, hah.trans hσeh, haT.trans hσeT, hk'', hproc⟩
  · -- a lock elsewhere at the opening's height contradicts the high-target cover
    exfalso
    have hTK := hT j Q run hQdr hQ hready (by linarith only [hQ2, hstep2, hBz', hΔ]) (j' + 1) hj'l
      (by change evtTime r j' ≤ _; rw [htj', hstep1]; linarith only)
    obtain ⟨hsub, hσ⟩ :=
      fgBeforeCall_sub_atCut (r := r) (y := r.2.key v) (q := q) (Nat.lt_succ_self j')
    have hXs : ((Reads.atCut r (r.2.key v) (j' + 1)).node.fg.σ X.root).Th = X.root := by
      rw [hσ X hX, hXT, hXr]
    have hXh' : ((Reads.atCut r (r.2.key v) (j' + 1)).node.fg.σ X.root).h =
        (st'.σ (st'.σ E.root).Th).h := by
      rw [hσ X hX, hEr]
    have heq := fin_pair_on_line hTK hxh (Nat.lt_succ_of_lt hk) (Nat.lt_succ_of_lt hk) hj'l hs
      (by change (st'.σ (st'.σ E.root).Th).h < a'.h at hlt; omega) hfin
      (hsub hQst') (hsub hX) (hXQ.mono hsub) hXs hXh'
    exact hTne (heq.trans (by rw [hEr, hXT]; exact hXr))

end Consensus.EpbsGoldilocks

end
