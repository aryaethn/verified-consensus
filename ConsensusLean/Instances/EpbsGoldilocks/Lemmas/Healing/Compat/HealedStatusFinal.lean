module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointStatus
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache

/-! # The finalized case of a healed confirmation's status carry -/

public section

namespace Consensus.EpbsGoldilocks

open FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- At an honest cast on the source's line that omits its beacon, that beacon is a strict
ancestor of the finalized block. This holds even when the source's beacon is not high. -/
private theorem cast_floor_strictly_past_omitted_source (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {x : Node} {c : HeadVote (Fintype.card V)} {j : Nat}
    (hc : EmittedAt r c j) (hab : BallotAbove r x.root c)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqe : q.emittedHead = some c) (hin : ¬ ∃ B ∈ q.frame.tree, B.root = x.root) :
    ∃ R ∈ HonestBlocks r, ∃ F ∈ HonestBlocks r, R.root = x.root ∧ F.root = q.frame.F.root ∧
      R.slot < F.slot ∧ Goldilocks.Anc (HonestBlocks r) R F := by
  have hcoh := heldBlocks_coherent hv hnc
  obtain ⟨qq, hqq, hqqe, hqh⟩ := emittedAt_iff.mp hc
  have hjl := emittedAt_lt_length hv hc
  have hvh : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hqq hqqe
    have ht : r.2.cutTime (j + 1) = qq.time := by
      simp only [Model.Run.cutTime, hev]
      exact het
    exact ht.symm ▸ hqh
  obtain ⟨st, hst, hbd, hfr, -, hhi, -⟩ := Family.castStore_of_cast hq hqe
  have hstH : st.tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks hv hjl hvh (hhi h)
  have hheldS : ∀ B ∈ st.tree, B ∈ HeldBlocks r := fun _ h => honestBlocks_subset_held (hstH h)
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp hab
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, ⟨self, e, he, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq hqe
  obtain ⟨B, hB, hBr⟩ := tryHead_target_root A q.frame q.time self
    (cast_frame_F_mem r hv hq hqe) e he c hm
  rw [hfr] at hB
  obtain ⟨D, ⟨hD, hFD⟩, rfl⟩ := hB
  obtain rfl : D = T := hcoh.1 (hheldS D hD) (honestBlocks_subset_held hT) (hBr.trans hTr.symm)
  have hRD : st.Anc R D :=
    storeAnc_of_held_anc hcoh hst hheldS (hRT.mono honestBlocks_subset_held) hD
  have hRst : R ∈ st.tree := by
    rcases hRD.cases_head with he | ⟨W, hW, -⟩
    · exact he ▸ hD
    · exact hW.1
  have not_after (h : st.Anc st.F R) : False :=
    hin ⟨eraseBlock R, hfr ▸ ⟨R, ⟨hRst, h⟩, rfl⟩, hRr⟩
  rcases Goldilocks.Anc.total (Goldilocks.Store.accepted_tree _ _ _ _ hst).2.1 hRD hFD with h | h
  · rcases AC.slot_lt_of_store_anc hbd h with he | hlt
    · exact (not_after (by rw [he]; exact .refl)).elim
    · exact ⟨R, hR, st.F, hstH (Goldilocks.Store.cache_invariants _ _ _ _ hst).1,
        hRr, by rw [hfr]; rfl, hlt, h.mono hstH⟩
  · exact (not_after h).elim

/-- The cast floor is below a reset source. If that source is above the given slot, its
counted ballot precedes the cast. -/
theorem cast_floor_source (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {j : Nat} {c : HeadVote (Fintype.card V)}
    (hc : EmittedAt r c j) (hjz : r.2.cutTime (j + 1) ≤ z)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqe : q.emittedHead = some c) {F : Beacon (Fintype.card V)} (hF : F ∈ HonestBlocks r)
    (hFr : F.root = q.frame.F.root) {m : Nat} (hu : u ≤ m + 1) :
    ∃ l k P, ResetSources r g z l k ∧ P ∈ HonestBlocks r ∧ P.root = l.target.root ∧
      Goldilocks.Anc (HonestBlocks r) F P ∧
      (m < l.slot → ∃ a e, e < j ∧ EmittedAt r a e ∧ a.slot = l.slot ∧
        RunExtends r l.target a.target) := by
  classical
  obtain ⟨st, hR, -, hfr, -, hsub, -⟩ := Family.castStore_of_cast hq hqe
  have hj := emittedAt_lt_length hv hc
  have hcoh := heldBlocks_coherent hv hnc
  have hheld : ∀ B ∈ st.tree, B ∈ HeldBlocks r :=
    fun B hB => mem_heldBlocks.mpr ⟨_, j + 1, hsub hB⟩
  have hfFm := (Goldilocks.Store.cache_invariants _ _ _ _ hR).1
  have hFst : st.F = F := by
    apply hcoh.1 (hheld _ hfFm) (honestBlocks_subset_held hF)
    rw [hFr, hfr]
    rfl
  let Hs : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  have hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V := hD.2.2.1.2.1.1
  have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by linarith)
  have hcard : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext k
      simp [Hs, EnvPoint.HonestAt]
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hqcard : Hsᶜ.ncard <
      (Family.params (Reads.atCut r (r.2.key c.signer) (j + 1))).toParams.fg.q := by
    rw [hcard]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  have hHalf := committeeHonestHalf_of_healthy_gst hv hD.2.2.1
    (g_le_floor g (4 * r.1.ΔAC) (Int.mul_pos (by decide) r.1.ΔAC_pos))
  by_cases hhigh : resetHeight r g + 1 ≤ st.hj
  swap
  · have hV : Hsᶜ.ncard <
        2 * (Family.params (Reads.atCut r (r.2.key c.signer) (j + 1))).toParams.fg.q -
          Fintype.card V := by
      rw [hcard]
      change r.2.point.faultCount r.2.horizon <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
      omega
    obtain ⟨l, k, hl, hk, hkz, -, hlu⟩ := highSeed_of_drained_held hv hnc hD hHalf
    obtain ⟨x, i, hi, hx, X, hX, hXr, hXh⟩ := highAt_iff.mp (highLock_iff.mp hl).2
    have hR₂ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x i)).1
    have hheld₂ : (Reads.atCut r x i).node.fg.tree ⊆ HeldBlocks r :=
      fun _ h => mem_heldBlocks.mpr ⟨x, i, h⟩
    have hHon := store_subset_honestBlocks hv hi hx
    have hFX := Goldilocks.Anc.mono hHon
      (ProtocolBlocks.F_anc_of_hj_lt_of_safe hR hR₂ hcoh hheld hheld₂ hV
        (fun a b ha hb hav => FGProjection.RunCuts.held_atts_not_slashable r hv
          (S := HeldBlocks r) (fun _ h => h) (let ⟨Y, hY, h⟩ := ha; ⟨Y, hheld Y hY, h⟩)
          (let ⟨Y, hY, h⟩ := hb; ⟨Y, hheld₂ hY, h⟩) hav) hX (by omega))
    refine ⟨l, k, X, hl.resetSource hk hkz, hHon hX, hXr, hFst ▸ hFX, ?_⟩
    intro h
    exact (by omega : False).elim
  obtain ⟨Y, hY, a, ha, haH, hah, haT⟩ := ProtocolBlocks.J_honest_att hR hqcard hhigh
  obtain ⟨i, hij, t, o, hs, ho, hm⟩ := held_att_released_before hv
    (Fintype.card_pos_iff.mpr ⟨r.2.key c.signer⟩) (hsub hY) ha haH
  obtain ⟨l, hl, T, hT, hTr, P, hP, hPr, hTP⟩ := attSourcedByLock_iff.mp
    (attSourcedByLock_of_drained hv hnc hD) i _ t o hs ho haH a hm hah
  have hJm := (Goldilocks.Store.cache_invariants _ _ _ _ hR).2.1
  obtain rfl : T = st.J := hcoh.1 hT (hheld _ hJm) (hTr.trans haT)
  have hFP : Goldilocks.Anc (HeldBlocks r) F P := (hFst ▸
    Goldilocks.Anc.mono hheld (Goldilocks.Store.cache_invariants _ _ _ _ hR).2.2.1).trans hTP
  obtain ⟨⟨P', hP', hP'r⟩, d, e, hei, hd, hds, hld, -, -⟩ :=
    refinedCountedBefore_of_run_horizon hv hHalf l (i + 1) (highLock_iff.mp hl).1
  rw [hcoh.1 hP (honestBlocks_subset_held hP') (hPr.trans hP'r.symm)] at hFP
  have hi : i + 1 ≤ j := by omega
  have hiz := (cutTime_le hv (hi.trans (Nat.le_succ j)) hj).trans hjz
  have hFPh : Goldilocks.Anc (HonestBlocks r) F P' := by
    obtain ⟨v, e', t', he', ht', hk, hhon, hPv⟩ := hP'
    exact (store_anc_of_held_anc hcoh hFP hPv).mono
      (fun B hB => ⟨v, e', t', he', ht', hk, hhon, hB⟩)
  exact ⟨l, i + 1, P', hl.resetSource (hi.trans hj.le) hiz, hP', hP'r, hFPh,
    fun _ => ⟨d, e, by omega, hd, hds, hld⟩⟩

/-- A comparable node whose beacon descends from the finalized block fixes the status of
the earlier source on the finalized chain. -/
private theorem runExtends_floor_of_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {x y : Node} {R F T : Beacon (Fintype.card V)}
    (hR : R ∈ HonestBlocks r) (hRr : R.root = x.root) (hRF : R.slot < F.slot)
    (hT : T ∈ HonestBlocks r) (hTr : T.root = y.root)
    (hFT : Goldilocks.Anc (HonestBlocks r) F T) (hcmp : NodesComparable r x y) :
    RunExtends r x ⟨F.root, .pending⟩ := by
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  have hgeo {P Q : Beacon (Fintype.card V)} (h : Goldilocks.ParentIn (HonestBlocks r) P Q) :
      P.slot < Q.slot := by
    rcases honestChildBinds_iff.mp (honestChildBinds hv hnc) P h.1 Q h.2.1 h.2.2 with h | h <;>
      exact h.2.1
  rcases nodesComparable_iff.mp hcmp with h | h
  · obtain ⟨B, hB, hext⟩ := runExtends_iff.mp h
    exact runExtends_iff.mpr ⟨B, hB, extends_through_pending hinj hgeo hext hR hRr hRF T hT hTr hFT⟩
  · obtain ⟨B, -, hext⟩ := runExtends_iff.mp h
    obtain ⟨C, hC, hCr, hTC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B, ∅⟩) hinj hT
      (i := y.status) (y := x) (by cases y; simp_all)
    have hTR : Goldilocks.Anc (HonestBlocks r) T R := hinj hC hR (hCr.trans hRr.symm) ▸ hTC
    exact (not_le_of_gt hRF (slot_le_of_frame_anc (Φ := ⟨HonestBlocks r, B, ∅⟩) hgeo
      (hFT.trans hTR))).elim

private theorem runExtends_floor_of_resetSource (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) {L l : Lock} {n k j : Nat}
    (hL : ConfLock r b z (fun _ _ => True) L n) (hst : L.target.status ≠ .pending)
    (hprior : StatusPrior r (ConfLock r b z fun _ _ => True) z j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hj : j < r.2.events.length)
    (hl : ResetSources r g z l k) {R F P : Beacon (Fintype.card V)}
    (hR : R ∈ HonestBlocks r) (hRr : R.root = L.target.root) (hRF : R.slot < F.slot)
    (hRFa : Goldilocks.Anc (HonestBlocks r) R F)
    (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root)
    (hFP : Goldilocks.Anc (HonestBlocks r) F P)
    (hCount : L.slot < l.slot → ∃ d e, e < j ∧ EmittedAt r d e ∧ d.slot = l.slot ∧
      RunExtends r l.target d.target) : RunExtends r L.target ⟨F.root, .pending⟩ := by
  by_cases hle : l.slot ≤ L.slot
  · obtain ⟨v, e, p, -, hx, hbe, hez, hon, -⟩ := confLock_iff.mp hL
    have hcmp := confirmation_resetSource_comparable hv hnc hD hAdm hb hx hbe hez hon hl hle
    exact runExtends_floor_of_comparable hv hnc hR hRr hRF hP hPr hFP
      (nodesComparable_iff.mpr (nodesComparable_iff.mp hcmp).symm)
  · obtain ⟨d, e, hej, hd, hds, hld⟩ := hCount (by omega)
    obtain ⟨B, -, hext⟩ := runExtends_iff.mp hld
    have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
    obtain ⟨T, hT, hTr, hPT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B, ∅⟩) hinj hP
      (i := l.target.status) (y := d.target) (by rw [hPr]; exact hext)
    have hFT := hFP.trans hPT
    have hab := ballotAbove_iff.mpr ⟨R, hR, hRr, T, hT, hTr, hRFa.trans hFT⟩
    have hez := (cutTime_le hv (Nat.succ_le_succ hej.le) hj).trans hjz
    have hLd := statusPrior_iff.mp hprior L n hL hst d e hej hd hez (hds ▸ (by omega)) hab
    exact runExtends_floor_of_comparable hv hnc hR hRr hRF hT hTr hFT
      (nodesComparable_iff.mpr (Or.inl hLd))

/-- The regular read may confirm the preceding slot, so the drain bound is on `slot + 1` (for a
base `b ≥ 4Δu - 1`). -/
theorem confLock_drain_slot_le (hv : (epbsSystem ep V).Valid r) {z b : Time} {u : Nat}
    (hbu : 4 * r.1.ΔAC * u ≤ b + 1) {L : Lock} {n : Nat}
    (hL : ConfLock r b z (fun _ _ => True) L n) : u ≤ L.slot + 1 := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨v, e, p, -, hx, hbe, -⟩ := confLock_iff.mp hL
  obtain ⟨hi, Q, hQ, hQm, hconf⟩ := hx.read hv
  have ht := tallyRead_timing hv hi hQ
  rw [hQm] at ht
  by_contra! hlt
  have hle : (L.slot : Int) + 2 ≤ u := by exact_mod_cast hlt
  have htime := mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * r.1.ΔAC by positivity)
  have h1 : (1 : Time) ≤ r.1.ΔAC := hΔ
  rcases Compat.confirms_iff.mp hconf with ⟨hk, -⟩ | ⟨hk, -⟩
  · linarith [(ht.1 hk).1]
  · linarith [(ht.2 hk).2]

/-- After the drain-slot boundary, a cast omitting an earlier resolved confirmation
extends it at the finalized floor. Low justifications use the reset seed; high ones use
the lock behind the cast store's justification. -/
theorem statusFinalCase_confLock (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b + 1) :
    StatusFinalCase r (ConfLock r b z fun _ _ => True) z := by
  refine statusFinalCase_iff.mpr fun L n hL hst c j hc hjz _ hab hprior q hq hqe => ?_
  by_cases hin : ∃ B ∈ q.frame.tree, B.root = L.target.root
  · exact Or.inl hin
  right
  have hu := confLock_drain_slot_le hv hbu hL
  obtain ⟨R, hR, F, hF, hRr, hFr, hRF, hRFa⟩ :=
    cast_floor_strictly_past_omitted_source hv hnc hc hab hq hqe hin
  obtain ⟨l, k, P, hl, hP, hPr, hFP, hCount⟩ := cast_floor_source hv hnc hD hc hjz hq hqe hF hFr hu
  rw [← hFr]
  exact runExtends_floor_of_resetSource hv hnc hD hAdm hb hL hst hprior hjz
    (emittedAt_lt_length hv hc) hl hR hRr hRF hRFa hP hPr hFP hCount

/-- The cast floor is comparable with the confirmation beacon regardless of its height. -/
theorem fgAtCast_confLock (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b + 1) :
    FGAtCast r z (ConfLock r b z fun _ _ => True) := by
  refine fgAtCast_iff.mpr fun L n hL P hP hPr a j ha hjz _ _ hprior q hq hqa hqh => ?_
  have hj := emittedAt_lt_length hv ha
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]
    exact het
  obtain ⟨st, hr, -, hfr, -, hsub, -⟩ := Family.castStore_of_cast hq hqa
  have hF := store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) (hcut ▸ hqh)
    (hsub (Goldilocks.Store.cache_invariants _ _ _ _ hr).1)
  have hFr : st.F.root = q.frame.F.root := by rw [hfr]; rfl
  obtain ⟨l, k, X, hl, hX, hXr, hFX, hCount⟩ :=
    cast_floor_source hv hnc hD ha hjz hq hqa hF hFr (confLock_drain_slot_le hv hbu hL)
  have hcoh := heldBlocks_coherent hv hnc
  have hH := honestBlocks_subset_held (r := r)
  have hinj := hcoh.1.mono hH
  have hXP : RootsComparable r l.target.root L.target.root := by
    by_cases hle : l.slot ≤ L.slot
    · obtain ⟨v, e, p, -, hx, hbe, hez, hon, -⟩ := confLock_iff.mp hL
      exact rootsComparable_of_nodesComparable hv hnc ⟨X, hX, hXr⟩ ⟨P, hP, hPr⟩
        (confirmation_resetSource_comparable hv hnc hD hAdm hb hx hbe hez hon hl hle)
    · obtain ⟨d, e, hej, hd, hds, hld⟩ := hCount (by omega)
      have hPa := hprior d e hej hd (hds ▸ (by omega))
      obtain ⟨B, -, hext⟩ := runExtends_iff.mp hld
      obtain ⟨T, hT, hTr, hXT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B, ∅⟩) hinj hX
        (i := l.target.status) (y := d.target) (by rw [hXr]; exact hext)
      exact rootsComparable_of_common_ballot hcoh
        (ballotAbove_iff.mpr ⟨X, hX, hXr, T, hT, hTr, hXT⟩) hPa
  have lift {B C : Beacon (Fintype.card V)} (hC : C ∈ HonestBlocks r)
      (hBC : Goldilocks.Anc (HeldBlocks r) B C) : Goldilocks.Anc (HonestBlocks r) B C := by
    obtain ⟨v, i, t, hi, ht, hk, hon, hCv⟩ := hC
    exact (store_anc_of_held_anc hcoh hBC hCv).mono
      (fun D hD' => ⟨v, i, t, hi, ht, hk, hon, hD'⟩)
  rcases rootsComparable_iff.mp hXP X (hH hX) hXr P (hH hP) hPr with h | h
  · exact ⟨st.F, hF, hFr, Or.inr (hFX.trans (lift hP h))⟩
  · exact ⟨st.F, hF, hFr, (anc_comparable_of_common hinj hFX (lift hX h)).symm⟩

end Consensus.EpbsGoldilocks

end
