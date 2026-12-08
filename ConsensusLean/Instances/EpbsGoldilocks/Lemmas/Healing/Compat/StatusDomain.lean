module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusReadinessRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SlotStartOwn
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

/-! # The recorded walk domain of a carried FULL or EMPTY source -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC Family FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The first child binding a refined source is shared by every descendant through a strict
intermediate beacon. This lets a row's source determine the binding even when its carrier is
not the source itself. -/
private theorem binding_child_on_entry {n : Nat} {Φ : Frame n}
    (hinj : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    (hcoh : Goldilocks.Coherent Φ.tree) {P E O : Beacon n}
    (hP : P ∈ Φ.tree) (hO : O ∈ Φ.tree)
    (hPE : Φ.Anc P E) (hne : P ≠ E) (hEO : Φ.Anc E O)
    {status : Status} (hst : status ≠ .pending) {target : Node} (hroot : target.root = O.root)
    (hext : Extends Φ ⟨P.root, status⟩ target) :
    ∃ C ∈ Φ.tree, ChildBinds P C status ∧ Φ.Anc C E := by
  rcases hext.cases_head with he | ⟨x, ⟨B, hB, hBr, hl | ⟨hxp, C, hC, hCr, hb⟩⟩, htail⟩
  · have hPO : P = O := hinj hP hO ((congrArg Node.root he).trans hroot)
    exact (hne (Goldilocks.Anc.antisymm hcoh hPE (hPO ▸ hEO))).elim
  · exact (hst hl.1).elim
  · have hBP : B = P := hinj hB hP hBr
    subst B
    have hx : x = ⟨C.root, .pending⟩ := by
      cases x
      exact (Node.mk.injEq ..).mpr ⟨hCr.symm, hxp⟩
    obtain ⟨O', hO', hOr, hCO⟩ := anc_of_extends hinj hC (hx ▸ htail)
    obtain rfl : O' = O := hinj hO' hO (hOr.trans hroot)
    rcases Goldilocks.Anc.total hcoh hCO hEO with hCE | hEC
    · exact ⟨C, hC, hb, hCE⟩
    · rcases hEC.cases_tail with he | ⟨D, hED, hDC⟩
      · exact ⟨C, hC, hb, he ▸ .refl⟩
      · have hDP := hinj hDC.1 hP (Option.some.inj (hDC.2.2.symm.trans hb.1))
        exact (hne (Goldilocks.Anc.antisymm hcoh hPE (hDP ▸ hED))).elim

private theorem counted_held_early (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Lock → Nat → Prop} (hC : CountedBefore r Q)
    {L : Lock} {n : Nat} (hL : Q L n) {P : Beacon (Fintype.card V)}
    (hP : P ∈ HeldBlocks r) (hPr : P.root = L.target.root) :
    ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      P ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * L.slot + r.1.ΔAC := by
  obtain ⟨a, i, -, ha, hs, hab⟩ := countedBefore_iff.mp hC L n hL
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp hab
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  obtain ⟨U, hU, hUr⟩ := emitted_target_held hv hq hqa
  have hcoh := heldBlocks_coherent hv hnc
  have hRP : R = P := hcoh.1 (honestBlocks_subset_held hR) hP (hRr.trans hPr.symm)
  have hTU : T = U := hcoh.1 (honestBlocks_subset_held hT) (mem_heldBlocks.mpr ⟨_, _, hU⟩)
    (hTr.trans hUr.symm)
  subst R T
  refine ⟨r.2.key a.signer, i + 1, emittedAt_lt_length hv ha, ?_, ?_, hs ▸ (emittedAt_time hv ha).2⟩
  · change r.2.point.HonestAt _ (evtTime r i)
    rwa [(head_cast_sends hv hq hqa).2.1]
  · by_cases h : P = U
    · exact h ▸ hU
    · exact ((store_anc_of_held_anc hcoh (hRT.mono honestBlocks_subset_held) hU).mem h).1

/-- **The recorded domain carries a refined source.** A high left entry beyond the source
has a comparable refined row source. The first child binding the carried status is on the
line to that entry, so it is frozen together with the row's carrier. -/
theorem statusDomainInput_of_drained_by (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q) (hCH : CountedHonest r Q)
    (hS : RefinedSameSlot r Q) {H : Nat} (hA : AttSourcedByLockBy r Q H z)
    (hQh : ∀ L n, Q L n → HighAt r H L.target.root)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b) :
    StatusDomainInput r Q z := by
  classical
  apply statusDomainInput_iff.mpr
  intro L n hL hst c j hc hjz hlt hab hprior q hq hqe hBf a d hd
  let v := r.2.key c.signer
  let sp := params (Reads.atCut r v j)
  have hjl := emittedAt_lt_length hv hc
  have ht := (head_cast_sends hv hq hqe).2.1
  obtain ⟨p, hp, hpe, hph⟩ := emittedAt_iff.mp hc
  have hvh : r.2.point.HonestAt v (evtTime r j) := by rwa [(head_cast_sends hv hp hpe).2.1]
  have hqh := ht ▸ hvh
  obtain ⟨st, hr, _, hfr, hlo, hhi, -⟩ := Family.castStore_of_cast hq hqe
  obtain ⟨A, ⟨-, hKeep, hEnv, hObs⟩, -, -, -, -, -, hWI, -, -, -, -, -, -⟩ :=
    walkInput_of_head_cast_lower r hv hq hqe
  obtain ⟨B, hB, hBr⟩ := hBf
  obtain ⟨P, ⟨hP, hFP⟩, hPB⟩ := hfr ▸ hB
  have hPr : P.root = L.target.root := (congrArg (fun X : Beacon _ => X.root) hPB).trans hBr
  have htarget : L.target = ⟨B.root, L.target.status⟩ := by
    cases h : L.target
    rw [h] at hBr
    exact (Node.mk.injEq ..).mpr ⟨hBr.symm, rfl⟩
  have hcoh := heldBlocks_coherent hv hnc
  have hHon : st.tree ⊆ HonestBlocks r := fun _ h => store_subset_honestBlocks hv hjl hvh (hhi h)
  have hHeld : ∀ B ∈ st.tree, B ∈ HeldBlocks r := fun _ h => honestBlocks_subset_held (hHon h)
  have hFpre := (cast_pre_finalized_anc hv hq hqe (st := st) hr hfr hhi).trans (hFP.mono hhi)
  have hFpreH := Goldilocks.Anc.mono (store_subset_honestBlocks hv hjl hvh) hFpre
  have hΔ := r.1.ΔAC_pos
  have hg : g ≤ 4 * r.1.ΔAC * (c.slot - 1 : Nat) := (hQg L n hL).trans (by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact_mod_cast (show L.slot ≤ c.slot - 1 by omega))
  have hcmp (L' n') (hL' : Q L' n') (hn' : n' ≤ j) :=
    sourcesComparable_before hv hnc hC hS hQz hBA hL hst hc hjz hlt hprior hL' hn'
  have hroot (L' n') (hL' : Q L' n') (hn' : n' ≤ j) : RootsComparable r L'.target.root P.root := by
    rw [hPr]
    exact rootsComparable_of_nodesComparable hv hnc (refinedCountedBefore_iff.mp hC L' n' hL').1
      ⟨P, hHon hP, hPr⟩ (nodesComparable_iff.mpr (nodesComparable_iff.mp (hcmp L' n' hL' hn')).symm)
  obtain ⟨hs, hf, -⟩ := cast_times hv hq hqe (by omega)
  let freezeTime := freeze sp (sp.slot q.time)
  let Φ := eraseFrame st.toFrame
  let S := {X ∈ Φ.tree | A.targetStamp ⟨X.root, .pending⟩ < ETime.of freezeTime ∨
    ∃ Y ∈ Φ.tree, Y.slot = sp.slot q.time ∧ Φ.Anc X Y}
  have frozen_old {W : Beacon (Fintype.card V)} {i : Nat}
      (hWi : W ∈ (Reads.atCut r v i).node.fg.tree) (hi : i ≤ j) (hit : r.2.cutTime i < freezeTime)
      (hFW : st.Anc st.F W) (hW : W ∈ st.tree) : eraseBlock W ∈ S :=
    ⟨⟨W, ⟨hW, hFW⟩, rfl⟩, Or.inl (cast_pending_stamp_of_early_cut hv hjl hi hWi hit hKeep)⟩
  have frozen_new {W X : Beacon (Fintype.card V)} (hW : W ∈ st.tree) (hWs : W.slot = c.slot)
      (hX : X ∈ st.tree) (hFX : st.Anc st.F X) (hXW : st.Anc X W) : eraseBlock X ∈ S :=
    ⟨⟨X, ⟨hX, hFX⟩, rfl⟩, Or.inr ⟨eraseBlock W, ⟨W, ⟨hW, hFX.trans hXW⟩, rfl⟩,
      hWs.trans hs.symm, anc_erase (Goldilocks.Anc.restrict hFX hXW)⟩⟩
  have relay {W : Beacon (Fintype.card V)} {K : Lock} {m : Nat} (hK : Q K m)
      (hWK : W.root = K.target.root) (hWH : W ∈ HeldBlocks r) (hKs : K.slot < c.slot)
      (hFW : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F W) :
      ∃ i ≤ j, W ∈ (Reads.atCut r v i).node.fg.tree ∧ r.2.cutTime i < freezeTime := by
    rw [show freezeTime = _ from hf]
    exact line_stored_before_cast_freeze hv hD.2.2.2.1.1 hvh hjz hq hqe hg hKs
      (counted_held_early hv hnc hCH.countedBefore hK hWH hWK) hFW
  obtain ⟨k, hkj, hPk, hkt⟩ := relay hL hPr (hHeld P hP) hlt hFpreH
  have hPS := frozen_old hPk hkj hkt hFP hP
  let good := fun W => W = P ∨ ∃ C ∈ st.tree,
    st.Anc st.F C ∧ ChildBinds P C L.target.status ∧ st.Anc C W ∧ eraseBlock C ∈ S
  have hRows := cast_rows_of_slot_start_proposal_by hv hnc hD (slotStart_block_own hv)
    (countedHonest_iff.mp hCH) hA hq hqe hqh hjz (by omega) hg hr hfr hlo hhi hP hFP
    (fun K m hm hK => hroot K m hK hm)
  have hPh := cast_high_of_highAt hv hnc (j := j) hr hhi hP (hPr.symm ▸ hQh L n hL)
  obtain ⟨W, _, hWS, hgW, hPW, hWv⟩ := castWalkDomain hr hP hFP hPS hPh
    (good := good) (Or.inl rfl) (by
      intro E hE Y hY hET hEh hEY hh
      by_cases hEP : st.Anc E P
      · exact Or.inl hEP
      right
      obtain ⟨U, hU, att, hatt, hHonest, hHeight, hEntry⟩ :=
        cast_left_entry_row hr (cast_fg_honest_quorum hD v (j + 1)) hY hET (by omega) hEY hh
      obtain ⟨K, m, hmj, hK, -, hcase, E', hE', hEr', O, hO, hOr, hEO⟩ :=
        hRows U hU att hatt hHonest (by omega)
      have hEE' : E' = E := hcoh.1 hE' (hHeld E hE) (hEr'.trans hEntry)
      subst E'
      obtain ⟨O', hO', hOr'⟩ := (refinedCountedBefore_iff.mp hC K m hK).1
      have hOO' : O' = O := hcoh.1 (honestBlocks_subset_held hO') hO (hOr'.trans hOr.symm)
      subst O'
      have hEO' : Goldilocks.Anc (HonestBlocks r) E O := by
        obtain ⟨w, i, t, hi, ht0, htime, hwh, hOi⟩ := hO'
        exact (store_anc_of_held_anc hcoh hEO hOi).mono
          (fun X hX => ⟨w, i, t, hi, ht0, htime, hwh, hX⟩)
      have hlocal (X : Beacon (Fintype.card V)) (hX : X ∈ st.tree) :
          ∀ {D}, Goldilocks.Anc (HonestBlocks r) D X → st.Anc D X :=
        fun h => storeAnc_of_held_anc hcoh hr hHeld (h.mono honestBlocks_subset_held) hX
      have hExt : RunExtends r L.target K.target := by
        rcases nodesComparable_iff.mp (hcmp K m hK hmj) with he | he
        · exact he
        · exfalso
          obtain ⟨F, -, he⟩ := runExtends_iff.mp he
          obtain ⟨P', hP', hPr', hOP⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩)
            (hcoh.1.mono honestBlocks_subset_held) hO'
            (show Extends _ ⟨O.root, K.target.status⟩ L.target by
              cases h : K.target
              rw [h] at hOr
              simpa only [h, hOr] using he)
          have hPP' : P' = P :=
            hcoh.1 (honestBlocks_subset_held hP') (hHeld P hP) (hPr'.trans hPr.symm)
          exact hEP (hlocal P hP (hEO'.trans (hPP' ▸ hOP)))
      obtain ⟨F, -, hExt⟩ := runExtends_iff.mp hExt
      obtain ⟨O', hO'', hOr', hPO⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩)
        (hcoh.1.mono honestBlocks_subset_held) (hHon hP)
        (show Extends _ ⟨P.root, L.target.status⟩ K.target by
          rw [hPr, ← hBr, ← htarget]; exact hExt)
      have hOO' : O' = O := hcoh.1 (honestBlocks_subset_held hO'') hO (hOr'.trans hOr.symm)
      subst O'
      have hPE : Goldilocks.Anc (HonestBlocks r) P E := by
        rcases Goldilocks.Anc.total (hcoh.mono honestBlocks_subset_held) hPO hEO' with he | he
        · exact he
        · exact (hEP (hlocal P hP he)).elim
      have hPne : P ≠ E := fun he => hEP (he ▸ .refl)
      obtain ⟨C, hCH, hBind, hCE⟩ := binding_child_on_entry (Φ := ⟨HonestBlocks r, F, ∅⟩)
        (hcoh.1.mono honestBlocks_subset_held) (hcoh.mono honestBlocks_subset_held)
        (hHon hP) hO' hPE hPne hEO' hst hOr.symm (by rw [hPr, ← hBr, ← htarget]; exact hExt)
      have hCEs := hlocal E hE hCE
      have hC : C ∈ st.tree := if he : C = E then he ▸ hE else (Goldilocks.Anc.mem hCEs he).1
      have hFC := hFP.tail ⟨hP, hC, hBind.1⟩
      rcases hcase with hKs | ⟨T, hT, hTr, hcase⟩
      · obtain ⟨i, hij, hOi, hit⟩ := relay hK hOr hO hKs (hFpreH.trans hPO)
        have hOs := hlo (fg_blocks_mono hv v hij hOi)
        have hPOs := hlocal O hOs hPO
        have hCOs := hlocal O hOs (hCE.trans hEO')
        have hCi := anc_stored hv v (show i ≤ j + 1 by omega) hOi (hCOs.mono hhi)
        exact ⟨O, hOs, frozen_old hOi hij hit (hFP.trans hPOs) hOs,
          Or.inr ⟨C, hC, hFC, hBind, hCOs, frozen_old hCi hij hit hFC hC⟩, hPOs, hlocal O hOs hEO'⟩
      · have hTE : T = E := hcoh.1 (hHeld T hT) (hHeld E hE) (hTr.trans hEntry)
        subst T
        rcases hcase with he | ⟨W, hW, hWs, hEW, hPW⟩
        · exact (hEP he).elim
        · have hCW := hCEs.trans hEW
          exact ⟨W, hW, frozen_new hW hWs hW (hFP.trans hPW) .refl,
            Or.inr ⟨C, hC, hFC, hBind, hCW, frozen_new hW hWs hC hFC hCW⟩, hPW, hEW⟩)
  have viable {X : Beacon (Fintype.card V)} (hXS : eraseBlock X ∈ S)
      (hFX : st.Anc st.F X) (hXW : st.Anc X W) : eraseBlock X ∈ Φ.viableTree S :=
    ⟨hXS, anc_erase (Goldilocks.Anc.restrict (show st.Anc st.F st.F from .refl) hFX),
      eraseBlock W, hWS, hWv, anc_erase (Goldilocks.Anc.restrict hFX hXW)⟩
  have hPV := viable hPS hFP hPW
  have hBind : eraseBlock P ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree S,
      ChildBinds (eraseBlock P) C L.target.status := by
    rcases hgW with he | ⟨C, _, hFC, hBind, hCW, hCS⟩
    · exact Or.inl (he ▸ hWv)
    · exact Or.inr ⟨eraseBlock C, viable hCS hFC hCW, hBind⟩
  obtain ⟨b, hb, hbt⟩ := block_entry_of_early_cut hv hjl hkj hPk
  have hbA : (B, b) ∈ A.blocks := by
    rw [← hPB]
    rcases hKeep _ hbt with h | h
    · exact h
    · rwa [blocks_erased hv v j _ hbt] at h
  obtain ⟨hFull, hFresh⟩ := status_checks_at_cast hv hnc hD hAdm hC hQg hL hst hc hjz hlt hq hqe
    hB hBr A hEnv hObs ⟨b, hb.trans_lt hkt, hbA⟩
  have hPV' : B ∈ q.frame.viableTree {X ∈ q.frame.tree |
      A.targetStamp ⟨X.root, .pending⟩ < ETime.of freezeTime ∨
        ∃ Y ∈ q.frame.tree, Y.slot = sp.slot q.time ∧ q.frame.Anc X Y} := by
    rw [hfr, ← hPB]; exact hPV
  rw [htarget]
  refine AC.walkDomain_of_status hPV' ?_ hFull hFresh a d ?_
  · rw [hfr, ← hPB]; exact hBind
  · rw [hWI]; exact hd

/-- The recorded domain with attestation provenance over the entire run. -/
theorem statusDomainInput_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q) (hCH : CountedHonest r Q)
    (hS : RefinedSameSlot r Q) {H : Nat} (hA : AttSourcedByLock r Q H)
    (hQh : ∀ L n, Q L n → HighAt r H L.target.root)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b) :
    StatusDomainInput r Q z :=
  statusDomainInput_of_drained_by hv hnc hD hAdm hC hCH hS hA.byTime hQh hQg hQz hBA

/-- **Status domain for the bounded high-lock family.** The drained committee bound supplies
the horizon-honest counted ballot without adding a premise to the status-carry assembly. -/
theorem statusDomainInput_of_drained_high (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    {σ H : Nat} (hgσ : g ≤ 4 * r.1.ΔAC * σ) :
    let Q := fun L n => HighLock r σ H L n ∧ n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z
    RefinedCountedBefore r Q → RefinedSameSlot r Q → AttSourcedByLock r Q H →
    (∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b) →
    StatusDomainInput r Q z := by
  intro Q hC hS hA hBA
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ
  have hCH : CountedHonest r Q := countedHonest_iff.mpr fun L n hL =>
    countedHonest_iff.mp (countedHonest_high hv hF) L n hL.1
  have hΔ := r.1.ΔAC_pos
  refine statusDomainInput_of_drained hv hnc hD hAdm hC hCH hS hA
    (fun L n hL => (highLock_iff.mp hL.1).2) ?_ (fun _ _ hL => hL.2.2) hBA
  intro L n hL
  exact hgσ.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast jointLock_slot_ge (highLock_iff.mp hL.1).1) (by positivity))

end Consensus.EpbsGoldilocks

end
