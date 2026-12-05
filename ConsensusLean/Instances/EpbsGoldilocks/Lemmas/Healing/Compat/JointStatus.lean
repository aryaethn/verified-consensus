module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCutBounded
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LowFinalized
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The finalized case of a carried status, for high sources (`StatusFinalCase`)

At a later honest cast above a FULL or EMPTY source `L = ⟨P, st⟩` whose beacon is not in the
cast frame, `P` is strictly below the cast frame's finalized block `F`. `F` is justified above the
reset height `H` (a low justification puts `F` below `P`, G1.2), so its justification carries an
honest attestation above `H`, sourced by a lock `L'` of the source family whose beacon is at or
above `F`. Sources are refined-comparable, and `L'` is not below `P`, so `L.target ⪯ L'.target`;
the refined path from `⟨P, st⟩` to `L'`'s beacon passes `⟨F, PENDING⟩`. Stock has no statuses
and no analogue; the beacon part mirrors stock's high case of the vote domain
(Goldilocks/Lemmas/Growing/Healing/Kernel/VoteDomain.lean:138-176). -/

public section

namespace Consensus.EpbsGoldilocks

open FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Slots rise along ancestry in a frame whose parent edges raise the slot. -/
theorem slot_le_of_frame_anc {n : Nat} {Φ : Frame n}
    (hgeo : ∀ {P Q : Beacon n}, Goldilocks.ParentIn Φ.tree P Q → P.slot < Q.slot)
    {X Y : Beacon n} (h : Φ.Anc X Y) : X.slot ≤ Y.slot := by
  induction h with
  | refl => exact le_rfl
  | tail _ hp ih => exact ih.trans (hgeo hp).le

/-- **A refined path past a later block passes its PENDING node.** If `x` names a block `X` of a
slot below `M`'s and `y` names a descendant `Y` of `M`, every refined path from `x` to `y` enters
`M` at `⟨M, PENDING⟩`. -/
theorem extends_through_pending {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    (hgeo : ∀ {P Q : Beacon n}, Goldilocks.ParentIn Φ.tree P Q → P.slot < Q.slot)
    {x y : Node} (h : Extends Φ x y) {X M : Beacon n} (hX : X ∈ Φ.tree) (hXr : X.root = x.root)
    (hXM : X.slot < M.slot) :
    ∀ Y ∈ Φ.tree, Y.root = y.root → Φ.Anc M Y → Extends Φ x ⟨M.root, .pending⟩ := by
  induction h with
  | refl =>
    intro Y hY hYr hMY
    obtain rfl : Y = X := hRoot hY hX (hYr.trans hXr.symm)
    have := slot_le_of_frame_anc hgeo hMY
    omega
  | @tail w y hxw e ih =>
    intro Y hY hYr hMY
    obtain ⟨B, hB, hBr, he⟩ := e
    rcases he with ⟨-, hyr, -⟩ | ⟨hyp, C, hC, hCr, hbind⟩
    · obtain rfl : Y = B := hRoot hY hB (hYr.trans hyr)
      exact ih Y hY hBr hMY
    · obtain rfl : Y = C := hRoot hY hC (hYr.trans hCr.symm)
      rcases hMY.cases_tail with hMC | ⟨P', hMP', hp⟩
      · subst hMC
        have hy : y = ⟨Y.root, .pending⟩ := by
          cases y; simp only [Node.mk.injEq] at hCr hyp ⊢; exact ⟨hCr.symm, hyp⟩
        rw [← hy]
        exact hxw.tail ⟨B, hB, hBr, Or.inr ⟨hyp, Y, hC, hCr, hbind⟩⟩
      · obtain rfl : P' = B := hRoot hp.1 hB (Option.some.inj (hp.2.2.symm.trans hbind.1))
        exact ih P' hB hBr hMP'

/-- **The finalized case at one cast.** Under the horizon fault bound, for a source family whose
honest attestations above `H` are sourced inside it and whose targets are above `H`: let `L` be a
source, `c` an honest HEAD emitted at event `j` above `L`'s beacon, and `L` refined-comparable with
every source held by cut `j`. Then at `c`'s tally, `L`'s beacon is in the cast frame, or the
frame's `⟨F, PENDING⟩` extends `L.target`. (Only sources held by cut `j` are read: the
justification's attestation was released before event `j`, `held_att_released_before`.) -/
theorem statusFinal_at_cast_of_attSources (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V) {H : Nat}
    {A : Lock → Nat → Prop} {z : Time} (hA : AttSourcedByLockBy r A H z)
    (hAh : ∀ l n, A l n → HighAt r H l.target.root) {L : Lock}
    (hL : HighAt r H L.target.root)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hjz : r.2.cutTime (j + 1) ≤ z)
    (hab : BallotAbove r L.target.root c)
    (hcmp : ∀ L' n', A L' n' → n' ≤ j → NodesComparable r L.target L'.target)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqe : q.emittedHead = some c) :
    (∃ B ∈ q.frame.tree, B.root = L.target.root) ∨
      RunExtends r L.target ⟨q.frame.F.root, .pending⟩ := by
  by_cases hin : ∃ B ∈ q.frame.tree, B.root = L.target.root
  · exact Or.inl hin
  right
  have hnV : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨r.2.key c.signer⟩
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hCB := honestChildBinds hv hnc
  have hgeo : ∀ {P Q : Beacon (Fintype.card V)},
      Goldilocks.ParentIn (⟨HonestBlocks r, P, ∅⟩ : Frame (Fintype.card V)).tree P Q →
      P.slot < Q.slot := by
    intro P Q hp
    rcases honestChildBinds_iff.mp hCB P hp.1 Q hp.2.1 hp.2.2 with h | h <;> exact h.2.1
  obtain ⟨qq, hqq, hqqe, hqh⟩ := emittedAt_iff.mp hc
  have hjl := emittedAt_lt_length hv hc
  have hvh : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hqq hqqe
    have : r.2.cutTime (j + 1) = qq.time := by simp only [Model.Run.cutTime, hev]; exact het
    rw [this]; exact hqh
  obtain ⟨st, hst, hbd, hfr, -, hhi, -⟩ := Family.castStore_of_cast hq hqe
  have hsubH := store_subset_honestBlocks hv hjl hvh
  have hstH : st.tree ⊆ HonestBlocks r := fun _ h => hsubH (hhi h)
  have hheldS : ∀ B ∈ st.tree, B ∈ HeldBlocks r := fun _ h => honestBlocks_subset_held (hstH h)
  have hscoh := (Goldilocks.Store.accepted_tree _ _ _ _ hst).2.1
  -- the cast target names a block of the cast frame, above the source's beacon `R`
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp hab
  have hF := cast_frame_F_mem r hv hq hqe
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, ⟨self, e, he, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq hqe
  obtain ⟨B, hB, hBr⟩ := tryHead_target_root A q.frame q.time self hF e he c hm
  rw [hfr] at hB
  obtain ⟨D, ⟨hD, hFD⟩, rfl⟩ := hB
  obtain rfl : D = T := hinj (hstH hD) hT (hBr.trans hTr.symm)
  have hRD : st.Anc R D :=
    storeAnc_of_held_anc hcoh hst hheldS (hRT.mono honestBlocks_subset_held) hD
  have hRst : R ∈ st.tree := by
    rcases hRD.cases_head with he | ⟨W, hW, -⟩
    · exact he ▸ hD
    · exact hW.1
  -- `R` is strictly below the frame's finalized block
  have hRF : st.Anc R st.F ∧ R.slot < st.F.slot := by
    rcases Goldilocks.Anc.total hscoh hRD hFD with h | h
    · rcases AC.slot_lt_of_store_anc hbd h with he | hlt
      · exact absurd ⟨eraseBlock R, hfr ▸ ⟨R, ⟨hRst, by rw [he]; exact .refl⟩, rfl⟩, hRr⟩ hin
      · exact ⟨h, hlt⟩
    · exact absurd ⟨eraseBlock R, hfr ▸ ⟨R, ⟨hRst, h⟩, rfl⟩, hRr⟩ hin
  -- fewer than `2q − n`, so fewer than `q`, validators are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
      linarith only [hf])
  have hc' : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext k
      simp [Hs, EnvPoint.HonestAt]
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
      Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hV : Hsᶜ.ncard <
      2 * (Family.params (Reads.atCut r (r.2.key c.signer) (j + 1))).toParams.fg.q -
        (Family.params (Reads.atCut r (r.2.key c.signer) (j + 1))).toParams.n := by
    rw [hc']
    change r.2.point.faultCount r.2.horizon <
      2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
    omega
  have hqq : Hsᶜ.ncard <
      (Family.params (Reads.atCut r (r.2.key c.signer) (j + 1))).toParams.fg.q := by
    rw [hc']
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  -- the source's beacon is high, at an honest holder's cut
  obtain ⟨x, i, hi, hx, X, hX, hXr, hXh⟩ := highAt_iff.mp hL
  have hheld : ∀ (w : V) (k : Nat), (Reads.atCut r w k).node.fg.tree ⊆ HeldBlocks r :=
    fun w k _ h => mem_heldBlocks.mpr ⟨w, k, h⟩
  obtain rfl : R = X := hcoh.1 (honestBlocks_subset_held hR) (hheld x i hX) (hRr.trans hXr.symm)
  have hR₂ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x i)).1
  by_cases hhigh : H + 1 ≤ st.hj
  swap
  · -- a low justification: `F` is below `R` (G1.2), against `R ≺ F`
    exfalso
    have hFX := ProtocolBlocks.F_anc_of_hj_lt_h_of_safe hst hR₂ hcoh hheldS (hheld x i) hV
      (fun a b ha hb hav => FGProjection.RunCuts.held_atts_not_slashable r hv (S := HeldBlocks r)
        (fun _ h => h) (let ⟨Y, hY, h⟩ := ha; ⟨Y, hheldS Y hY, h⟩)
        (let ⟨Y, hY, h⟩ := hb; ⟨Y, hheld x i hY, h⟩) hav) hX (by omega)
    have hFXs : st.Anc st.F R :=
      storeAnc_of_held_anc hcoh hst hheldS (hFX.mono (hheld x i)) hRst
    rcases AC.slot_lt_of_store_anc hbd hFXs with he | hlt
    · rw [he] at hRF; omega
    · omega
  -- a high justification: an honest attestation names `J ⪰ F`, sourced by a lock of `Q`
  obtain ⟨Y, hY, a, ha, haH, hah, haT⟩ := ProtocolBlocks.J_honest_att hst hqq hhigh
  obtain ⟨j', hj', t, o, hs, ho, hom⟩ := held_att_released_before hv hnV (hhi hY) ha haH
  have hj'z := (cutTime_le hv (by omega : j' + 1 ≤ j + 1) hjl).trans hjz
  obtain ⟨l', hl', T', hT', hT'r, L', hL', hL'r, hT'L'⟩ :=
    attSourcedByLockBy_iff.mp hA j' _ t o hs ho hj'z haH a hom hah
  have hJm : st.J ∈ st.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hst).2.1
  obtain rfl : T' = st.J := hcoh.1 hT' (hheldS _ hJm) (hT'r.trans haT)
  have hFJ : Goldilocks.Anc (HeldBlocks r) st.F st.J :=
    Goldilocks.Anc.mono hheldS (Goldilocks.Store.cache_invariants _ _ _ _ hst).2.2.1
  -- `L'` is an honest block (high, at an honest holder's cut), at or above `F`
  obtain ⟨x', i', hi', hx', X', hX', hX'r, -⟩ := highAt_iff.mp (hAh l' (j' + 1) hl')
  obtain rfl : L' = X' := hcoh.1 hL' (hheld x' i' hX') (hL'r.trans hX'r.symm)
  have hL'H : L' ∈ HonestBlocks r := store_subset_honestBlocks hv hi' hx' hX'
  have hFL' : Goldilocks.Anc (HonestBlocks r) st.F L' :=
    (store_anc_of_held_anc hcoh (hFJ.trans hT'L') hX').mono
      (store_subset_honestBlocks hv hi' hx')
  rw [hfr]
  change RunExtends r L.target ⟨st.F.root, .pending⟩
  rcases nodesComparable_iff.mp (hcmp l' (j' + 1) hl' hj') with h | h
  · -- `L.target ⪯ l'.target`: the path passes `⟨F, PENDING⟩`
    obtain ⟨B₀, hB₀, hext⟩ := runExtends_iff.mp h
    exact runExtends_iff.mpr ⟨B₀, hB₀, extends_through_pending (Φ := ⟨HonestBlocks r, B₀, ∅⟩)
      hinj hgeo hext hR hRr hRF.2 L' hL'H hX'r hFL'⟩
  · -- `l'.target ⪯ L.target` puts `L'` below `R`, against `R ≺ F ⪯ L'`
    exfalso
    obtain ⟨B₀, -, hext⟩ := runExtends_iff.mp h
    obtain ⟨C, hC, hCr, hLC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B₀, ∅⟩) hinj hL'H
      (i := l'.target.status) (y := L.target) (by rw [hX'r]; exact hext)
    obtain rfl : C = R := hinj hC hR (hCr.trans hRr.symm)
    have h1 := slot_le_of_frame_anc (Φ := ⟨HonestBlocks r, B₀, ∅⟩) hgeo hLC
    have h2 := slot_le_of_frame_anc (Φ := ⟨HonestBlocks r, B₀, ∅⟩) hgeo hFL'
    omega

/-- Bounded finality when the carried source and attestation sources share a family. -/
theorem statusFinal_at_cast_by (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V) {H : Nat}
    {Q : Lock → Nat → Prop} {z : Time} (hA : AttSourcedByLockBy r Q H z)
    (hQh : ∀ l n, Q l n → HighAt r H l.target.root) {L : Lock} {n : Nat} (hL : Q L n)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hjz : r.2.cutTime (j + 1) ≤ z)
    (hab : BallotAbove r L.target.root c)
    (hcmp : ∀ L' n', Q L' n' → n' ≤ j → NodesComparable r L.target L'.target)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqe : q.emittedHead = some c) :
    (∃ B ∈ q.frame.tree, B.root = L.target.root) ∨
      RunExtends r L.target ⟨q.frame.F.root, .pending⟩ :=
  statusFinal_at_cast_of_attSources hv hnc hf hA hQh (hQh L n hL) hc hjz hab hcmp hq hqe

/-- The finalized case with run-wide attestation sourcing. -/
theorem statusFinal_at_cast (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V) {H : Nat}
    {Q : Lock → Nat → Prop} (hA : AttSourcedByLock r Q H)
    (hQh : ∀ l n, Q l n → HighAt r H l.target.root) {L : Lock} {n : Nat} (hL : Q L n)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hab : BallotAbove r L.target.root c)
    (hcmp : ∀ L' n', Q L' n' → n' ≤ j → NodesComparable r L.target L'.target)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqe : q.emittedHead = some c) :
    (∃ B ∈ q.frame.tree, B.root = L.target.root) ∨
      RunExtends r L.target ⟨q.frame.F.root, .pending⟩ :=
  statusFinal_at_cast_by hv hnc hf hA.byTime hQh hL hc le_rfl hab hcmp hq hqe

/-- **`StatusFinalCase` for high sources with pairwise comparable sources**
(`statusFinal_at_cast`). -/
theorem statusFinalCase_of_sources (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V) {H : Nat}
    {Q : Lock → Nat → Prop} {z : Time} (hA : AttSourcedByLock r Q H)
    (hQh : ∀ l n, Q l n → HighAt r H l.target.root)
    (hcmp : ∀ L n L' n', Q L n → Q L' n' → NodesComparable r L.target L'.target) :
    StatusFinalCase r Q z := by
  rw [statusFinalCase_iff]
  intro L n hL _ c j hc _ _ hab _ q hq hqe
  exact statusFinal_at_cast hv hnc hf hA hQh hL hc hab (fun L' n' hL' _ => hcmp L n L' n' hL hL')
    hq hqe

end Consensus.EpbsGoldilocks

end
