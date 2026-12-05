module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.FrameLag
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.FrameWindow
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldSafety
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window

public section

/-! # The FG share boundary at the reset -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {g : Time}

private theorem sign_cut_le_endCut {y i att} (hs : SignAt r y i att)
    {t : Time} (ht : evtTime r i ≤ t) :
    i + 1 ≤ ((epbsSystem ep V).trace r).endCut t := by
  obtain ⟨_, hi, _⟩ := hs
  exact Nat.le_findGreatest (show i + 1 ≤ r.2.events.length from hi) ht

private theorem mem_foldLog_middle {α β γ : Type} (f : β → α → β × List γ)
    (start : β) (pre post : List α) (x : α) {e : γ}
    (he : e ∈ (f (CallLog.foldLog f start pre).1 x).2) :
    e ∈ (CallLog.foldLog f start (pre ++ x :: post)).2 := by
  let step := fun (r : β × List γ) a => let u := f r.1 a; (u.1, r.2 ++ u.2)
  change e ∈ ((pre ++ x :: post).foldl step (start, [])).2
  rw [List.foldl_append, List.foldl_cons]
  have keep (xs : List α) (r : β × List γ) (h : e ∈ r.2) :
      e ∈ (xs.foldl step r).2 := by
    induction xs generalizing r with
    | nil => exact h
    | cons a xs ih => exact ih (step r a) (List.mem_append_left _ h)
  exact keep post _ (List.mem_append_right _ he)

open Goldilocks Model Family FGProjection in
/-- The FG duty responsible for a release is logged as a signing in that very tick. -/
private theorem signAt_of_release {v j t} {o : Wire.Object (Fintype.card V)} {a}
    (hs : r.2.SendsAt v j t) (ho : o ∈ r.2.releasesAt j)
    (hm : o.msg = .data (.fg a)) : SignAt r v j a := by
  obtain ⟨he, _, hawake, hsel, pre, post, hsplit, hatt⟩ :=
    RunCuts.released_fg_attest r.2 hs ho hm
  let P := protoOf (epbsFamily ep) r.1
  let nd := r.2.stateBefore j v
  let start : CallLog.EngineNode ep r.1 := ⟨P.clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
  let mid := (CallLog.runDutiesLog r.2 v start pre).1.1
  have hmid : Calls.AttestsAt mid.st a := by
    exact (congrArg (fun x => x.1.st) (CallLog.runDutiesLog_state r.2 v start pre)).symm ▸ hatt
  obtain ⟨hp, B, Λ, hB, hsign⟩ := Calls.attestsAt_iff.mp hmid
  let e : LogEntry (params mid.st) := ⟨.duty .attest, .fg (.attest B (some a)),
    (Node.acToFG mid.st.node mid.st.time).1.ac, (Node.acToFG mid.st.node mid.st.time).1.ac⟩
  have hact : e ∈ (CallLog.actLog mid.st .attest).2 := by
    classical
    simp only [CallLog.actLog, hp, hB, hsign]
    exact List.mem_append_right _ List.mem_cons_self
  have hduty : e ∈ (CallLog.dutyStepLog r.2 v mid .attest).2 := by
    simp only [CallLog.dutyStepLog, hsel, ↓reduceIte]
    exact List.mem_append_left _ hact
  have hlog : e ∈ (CallLog.runDutiesLog r.2 v start (P.duties t)).2 := by
    change P.duties t = pre ++ .attest :: post at hsplit
    rw [hsplit]
    exact mem_foldLog_middle _ _ _ _ _ hduty
  refine ⟨B, (List.getElem?_eq_some_iff.mp he).1, e, ?_, rfl⟩
  simp only [eventLog, he, CallLog.tickLog, hawake, ↓reduceIte]
  exact List.mem_append_left _ hlog

/-- A held row of a horizon-honest signer was signed by it at this event or earlier. -/
theorem signAt_of_held_row (hv : (epbsSystem ep V).Valid r) {y i B row}
    (hB : B ∈ (Reads.atCut r y (i + 1)).node.fg.tree) (ha : row ∈ B.fgPayload)
    (hh : r.2.point.HonestAt (r.2.key row.val) r.2.horizon) :
    ∃ j ≤ i, SignAt r (r.2.key row.val) j row := by
  obtain ⟨j, hj, t, o, hs, ho, hm⟩ := signed_release_of_held_row hv hB ha hh
  exact ⟨j, hj, signAt_of_release hs ho hm⟩

/-- A member of the finite honest snapshot is bounded by the snapshot height. -/
theorem hmax_at_resetCut_le_resetHeight {y : V} (hy : r.2.point.HonestAt y (resetCut r g)) :
    (Reads.atCut r y (((epbsSystem ep V).trace r).endCut (resetCut r g))).node.fg.hmax ≤
      resetHeight r g := by
  unfold resetHeight
  apply le_csSup
  · let i := ((epbsSystem ep V).trace r).endCut (resetCut r g)
    refine (Set.finite_range fun v : V => (Reads.atCut r v i).node.fg.hmax).bddAbove.mono ?_
    rintro _ ⟨v, _, rfl⟩
    exact ⟨v, rfl⟩
  · exact ⟨y, hy, rfl⟩

open Goldilocks FGProjection.RunCuts in
private theorem held_atCut_of_served_accept {z t : Time} (hnet : NetService r g z)
    (hcatch : CatchRun r g (2 * r.1.ΔAC)) {x y k j B}
    (hx : r.2.point.HonestAt x (evtTime r k)) (ha : AcceptAt r x k B) (hkt : evtTime r k ≤ t)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hj : IsCall r y j) (hjz : evtTime r j ≤ z)
    (hcj : max g 0 + 2 * r.1.ΔAC ≤ evtTime r j)
    (hd : deadline r y j (max t g) r.1.ΔAC ≤ evtTime r j)
    (hF : ∀ l ≤ j, Anc (HonestBlocks r) (Reads.atCut r y l).node.fg.F B) :
    B ∈ (Reads.atCut r y j).node.fg.tree := by
  by_cases hkg : evtTime r k < max g 0
  · let P (l : Nat) := l ≤ j ∧ max g 0 + 2 * r.1.ΔAC ≤ evtTime r l
    have he : ∃ l, P l := ⟨j, le_rfl, hcj⟩
    let l := Nat.find he
    obtain ⟨hl, hlt⟩ := Nat.find_spec he
    have hfirst : FirstEventFrom r l (max g 0 + 2 * r.1.ΔAC) := by
      refine ⟨hl.trans_lt hj.1, hlt, ?_⟩
      intro m hm
      exact lt_of_not_ge fun ht => (not_le_of_gt hm) (Nat.find_min' he ⟨by omega, ht⟩)
    obtain ⟨m, hm, hma⟩ := hcatch x k B hx ha hkg y l
      (fun hf => hy (r.2.faultyAt_mono hcj hf)) hfirst (hF l hl)
    exact held_atCut_mono y ((Nat.succ_le_of_lt hm).trans hl) (accepted_mem_post hma)
  · have hdl : deadline r y j (max (evtTime r k) g) r.1.ΔAC ≤ evtTime r j := by
      apply le_trans _ hd
      unfold deadline
      have he := max_le_max hkt (le_refl g)
      cases lastRestart r y j with
      | none => exact add_le_add_left he _
      | some a => exact add_le_add_left (max_le_max he (le_refl a)) _
    obtain ⟨m, hm, hma, hmt⟩ := hnet.relay r hx ha
      ((le_max_left g 0).trans (not_lt.mp hkg)) hy hj hjz hdl (hF j le_rfl)
    have hmlt := lt_of_le_of_ne hm (fun h => (h ▸ hmt).not_ge hdl)
    exact held_atCut_mono y (Nat.succ_le_of_lt hmlt) (accepted_mem_post hma)

open Goldilocks FGProjection.RunCuts in
/-- Once a call is past the snapshot's relay deadline and the catch-up threshold,
its pre-event cache is at least the honest snapshot height. The two store-safety
inputs are stated on native cuts, independently of any projected run. -/
theorem resetHeight_le_hmax_after_service (hv : (epbsSystem ep V).Valid r)
    (hcoh : Coherent (HonestBlocks r))
    (hsafe : ∀ {a b},
      (∃ B ∈ HonestBlocks r, a ∈ B.fgPayload) → (∃ B ∈ HonestBlocks r, b ∈ B.fgPayload) →
      r.2.point.HonestAt (r.2.key a.val) r.2.horizon → ¬ FG.slashable a b)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    {z : Time} (hnet : NetService r g z) (hcatch : CatchRun r g (2 * r.1.ΔAC))
    (hcut : 0 ≤ resetCut r g) (hcz : resetCut r g ≤ r.2.horizon)
    {y j} (hy : r.2.point.HonestAt y (evtTime r j)) (hj : IsCall r y j)
    (hjz : evtTime r j ≤ z) (hcj : max g 0 + 2 * r.1.ΔAC ≤ evtTime r j)
    (hd : deadline r y j (max (resetCut r g) g) r.1.ΔAC ≤ evtTime r j) :
    resetHeight r g ≤ (Reads.atCut r y j).node.fg.hmax := by
  classical
  let t := resetCut r g
  let i := ((epbsSystem ep V).trace r).endCut t
  have hcut_le : i ≤ r.2.events.length := Nat.findGreatest_le _
  have htime {k : Nat} (hk : k < r.2.events.length) : evtTime r k = evTime r.2 k := by
    rw [evTime_of (List.getElem?_eq_getElem hk)]
    simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hk]
  have hmon {k l : Nat} (hkl : k ≤ l) (hl : l < r.2.events.length) :
      evtTime r k ≤ evtTime r l := by
    rw [htime (hkl.trans_lt hl), htime hl]
    exact evTime_mono r.2 hv hkl
  have htpre : ∀ k < i, evtTime r k ≤ t := by
    have ht : ((epbsSystem ep V).trace r).cutTime i ≤ t :=
      Nat.findGreatest_spec (P := fun k => ((epbsSystem ep V).trace r).cutTime k ≤ t)
        (Nat.zero_le _) hcut
    intro k hk
    exact (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (k + 1) i (by omega) hcut_le).trans ht
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  have hncard : Hᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    have he : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext k
      simp [H, EnvPoint.HonestAt]
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
      Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hb : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
      linarith only [hfault])
  have hH : ∃ v, r.2.point.HonestAt v t := by
    by_contra! h
    have hall : r.2.point.faultyAt r.2.horizon = Finset.univ := by
      ext v
      exact ⟨fun _ => Finset.mem_univ _, fun _ => r.2.faultyAt_mono hcz (not_not.mp (h v))⟩
    have hc : r.2.point.faultCount r.2.horizon = Fintype.card V := by
      change (r.2.point.faultyAt r.2.horizon).card = _
      rw [hall, Finset.card_univ]
    omega
  obtain ⟨x, hx, hxe⟩ : ∃ x, r.2.point.HonestAt x t ∧
      (Reads.atCut r x i).node.fg.hmax = resetHeight r g := by
    obtain ⟨v, hv⟩ := hH
    unfold resetHeight
    let M : Set Nat := {h | ∃ v, r.2.point.HonestAt v t ∧ (Reads.atCut r v i).node.fg.hmax = h}
    have hn : M.Nonempty := ⟨_, v, hv, rfl⟩
    have hm : M ⊆ Set.range (fun v : V => (Reads.atCut r v i).node.fg.hmax) := by
      rintro _ ⟨v, _, rfl⟩
      exact ⟨v, rfl⟩
    exact Nat.sSup_mem hn ((Set.finite_range _).bddAbove.mono hm)
  have hRx := reachable_atCut (r := r) x i
  obtain ⟨_, _, _, _, _, ⟨B, hB, hBh⟩, _⟩ := Store.cache_invariants _ _ _ _ hRx
  by_contra! hlow
  have hxs : (Reads.atCut r x i).node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => ⟨x, i, t, hcut_le, hcut, htpre, hx, h⟩
  have hys {k : Nat} (hk : k ≤ j) :
      (Reads.atCut r y k).node.fg.tree ⊆ HonestBlocks r := by
    intro C hC
    refine ⟨y, k, evtTime r j, hk.trans hj.1.le, ?_, ?_, hy, hC⟩
    · rw [htime hj.1]
      exact evTime_nonneg r.2 hv j
    · intro l hl
      exact hmon (by omega) hj.1
  have hq : Hᶜ.ncard < 2 * (Family.params (Reads.atCut r x i)).toParams.fg.q - Fintype.card V := by
    change Hᶜ.ncard < 2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
    omega
  have hF {k : Nat} (hk : k ≤ j) :
      Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F B := by
    have hle : (Reads.atCut r y k).node.fg.hmax ≤ ((Reads.atCut r x i).node.fg.σ B.root).h :=
      hBh.symm ▸ hxe.symm ▸ (hmax_mono_atCut (r := r) y hk).trans hlow.le
    have ha := ProtocolBlocks.F_anc_of_hmax_le_of_safe (reachable_atCut y k) hRx hcoh
      (hys hk) hxs (V := H) hq (fun a b ⟨C, hC, ha⟩ ⟨D, hD, hb⟩ hv =>
        hsafe ⟨C, hys hk hC, ha⟩ ⟨D, hxs hD, hb⟩ hv) hB hle
    exact ha.mono hxs
  have hBy : B ∈ (Reads.atCut r y j).node.fg.tree := by
    rcases held_atCut_source x i hB with hg | ⟨k, hk, ha⟩
    · rw [hg]
      exact ProtocolBlocks.genesis_mem (reachable_atCut y j)
    have hkt := htpre k hk
    have hxk := fun hf => hx (r.2.faultyAt_mono hkt hf)
    exact held_atCut_of_served_accept hnet hcatch hxk ha hkt hy hj hjz hcj hd (fun _ hl => hF hl)
  have hRy := reachable_atCut (r := r) y j
  have hσ := ProtocolBlocks.σ_eq_of_mem hRx hRy hcoh.1 hxs (hys le_rfl) hB hBy
  have hh := (Store.cache_invariants _ _ _ _ hRy).2.2.2.2.1 B hBy
  rw [← hσ, hBh, hxe] at hh
  omega

open Goldilocks FGProjection.RunCuts in
private theorem held_fgBeforeCall_of_relay (hv : (epbsSystem ep V).Valid r)
    (hcoh : Coherent (HonestBlocks r)) {H : Set (Fin (Fintype.card V))}
    (hq : Hᶜ.ncard < 2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    (hsafe : ∀ {a b},
      (∃ B ∈ HonestBlocks r, a ∈ B.fgPayload) → (∃ B ∈ HonestBlocks r, b ∈ B.fgPayload) →
      a.val ∈ H → ¬ FG.slashable a b)
    {z : Time} (hnet : NetService r g z) (hcatch : CatchRun r g (2 * r.1.ΔAC))
    {x y i j p q} (hx : r.2.point.HonestAt x (evtTime r i)) (hi : i < r.2.events.length)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hj : IsCall r y j) (hjz : evtTime r j ≤ z)
    (hcj : max g 0 + 2 * r.1.ΔAC ≤ evtTime r j)
    (hd : deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j)
    {B} (hB : B ∈ (fgBeforeCall r x i p).tree)
    (hle : (fgBeforeCall r y j q).hmax ≤ ((fgBeforeCall r x i p).σ B.root).h) :
    B ∈ (fgBeforeCall r y j q).tree := by
  have htime {k : Nat} (hk : k < r.2.events.length) : evtTime r k = evTime r.2 k := by
    rw [evTime_of (List.getElem?_eq_getElem hk)]
    simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hk]
  have hmon {k l : Nat} (hkl : k ≤ l) (hl : l < r.2.events.length) :
      evtTime r k ≤ evtTime r l := by
    rw [htime (hkl.trans_lt hl), htime hl]
    exact evTime_mono r.2 hv hkl
  have hsub {w k l} (hl : l < r.2.events.length) (hkl : k ≤ l+1)
      (hw : r.2.point.HonestAt w (evtTime r l)) :
      (Reads.atCut r w k).node.fg.tree ⊆ HonestBlocks r := by
    intro C hC
    refine ⟨w, k, evtTime r l, by omega, ?_, ?_, hw, hC⟩
    · rw [htime hl]; exact evTime_nonneg r.2 hv l
    · exact fun m hm => hmon (by omega) hl
  have hxs := (fgBeforeCall_tree_bounds (r := r) x i p).2.trans (hsub hi le_rfl hx)
  have hF {k : Nat} (hk : k ≤ j) :
      Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F B := by
    have hhk := (hmax_mono_atCut (r := r) y hk).trans
      ((hmax_bounds_fgBeforeCall y j q).1.trans hle)
    have hys := hsub hj.1 (show k ≤ j+1 by omega) hy
    have ha := ProtocolBlocks.F_anc_of_hmax_le_of_safe (reachable_atCut y k)
      (reachable_fgBeforeCall x i p) hcoh hys hxs (V := H) hq
      (fun a b ⟨C, hC, ha⟩ ⟨D, hD, hb⟩ hv => hsafe ⟨C, hys hC, ha⟩ ⟨D, hxs hD, hb⟩ hv) hB hhk
    exact ha.mono hxs
  apply (fgBeforeCall_tree_bounds y j q).1
  rcases held_atCut_source x (i+1) ((fgBeforeCall_tree_bounds x i p).2 hB) with hg | ⟨k, hk, ha⟩
  · rw [hg]
    exact ProtocolBlocks.genesis_mem (reachable_atCut y j)
  have hkt := hmon (Nat.le_of_lt_succ hk) hi
  have hxk := fun hf => hx (r.2.faultyAt_mono hkt hf)
  exact held_atCut_of_served_accept hnet hcatch hxk ha hkt hy hj hjz hcj hd (fun _ hl => hF hl)

open Goldilocks FGProjection.RunCuts in
theorem fgBeforeCall_honestBlocks (hv : (epbsSystem ep V).Valid r)
    {y i p} (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i)) :
    (fgBeforeCall r y i p).tree ⊆ HonestBlocks r := by
  intro B hB
  have htime {k : Nat} (hk : k < r.2.events.length) : evtTime r k = evTime r.2 k := by
    rw [evTime_of (List.getElem?_eq_getElem hk)]
    simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hk]
  refine ⟨y, i+1, evtTime r i, hi, ?_, ?_, hy, (fgBeforeCall_tree_bounds y i p).2 hB⟩
  · rw [htime hi]; exact evTime_nonneg r.2 hv i
  · intro j hj
    rw [htime (by omega), htime hi]
    exact evTime_mono r.2 hv (by omega)

open Goldilocks in
/-- After one relay deadline, an honest reader's FG frame key dominates the sender's key. -/
theorem fgBeforeCall_key_le_of_service (hv : (epbsSystem ep V).Valid r)
    (hcoh : Coherent (HonestBlocks r)) {H : Set (Fin (Fintype.card V))}
    (hq : Hᶜ.ncard < 2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    (hsafe : ∀ {a b},
      (∃ B ∈ HonestBlocks r, a ∈ B.fgPayload) → (∃ B ∈ HonestBlocks r, b ∈ B.fgPayload) →
      a.val ∈ H → ¬ FG.slashable a b)
    {z : Time} (hnet : NetService r g z) (hcatch : CatchRun r g (2 * r.1.ΔAC))
    {x y i j p q} (hx : r.2.point.HonestAt x (evtTime r i)) (hi : i < r.2.events.length)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hj : IsCall r y j) (hjz : evtTime r j ≤ z)
    (hcj : max g 0 + 2 * r.1.ΔAC ≤ evtTime r j)
    (hd : deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j) :
    let X := fgBeforeCall r x i p
    let Y := fgBeforeCall r y j q
    2 * X.hmax + (if X.hmax = X.hj + 1 then 1 else 0) ≤
      2 * Y.hmax + (if Y.hmax = Y.hj + 1 then 1 else 0) := by
  have hRx := reachable_fgBeforeCall (r := r) x i p
  have hRy := reachable_fgBeforeCall (r := r) y j q
  have hxs := fgBeforeCall_honestBlocks (p := p) hv hi hx
  have hys := fgBeforeCall_honestBlocks (p := q) hv hj.1 hy
  exact ProtocolBlocks.key_le_of_relay hRx hRy hcoh hxs hys hq
    (fun a b ⟨B,hB,ha⟩ ⟨C,hC,hb⟩ h => hsafe ⟨B,hys hB,ha⟩ ⟨C,hxs hC,hb⟩ h)
    (fun _ _ h hC => ProtocolBlocks.anc_of_anc_universe hRy hcoh hys h hC)
    (fun _ hB hle =>
      held_fgBeforeCall_of_relay hv hcoh hq hsafe hnet hcatch hx hi hy hj hjz hcj hd hB hle)

open Goldilocks in
/-- A constant frame key fixes the height and top bit; the justified block is common
in top frames by quorum intersection. -/
theorem frameWindow_of_constant_key (hv : (epbsSystem ep V).Valid r)
    (hcoh : Coherent (HonestBlocks r)) {H : Set (Fin (Fintype.card V))}
    (hq : Hᶜ.ncard < 2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    (hsafe : ∀ {a b},
      (∃ B ∈ HonestBlocks r, a ∈ B.fgPayload) → (∃ B ∈ HonestBlocks r, b ∈ B.fgPayload) →
      a.val ∈ H → ¬ FG.slashable a b)
    {lo hi : Time} {K : Nat}
    (hkey : ∀ y i p, p < (eventLog r y i).length → r.2.point.HonestAt y (evtTime r i) →
      lo ≤ evtTime r i → evtTime r i ≤ hi →
      let S := fgBeforeCall r y i p
      2 * S.hmax + (if S.hmax = S.hj + 1 then 1 else 0) = K) :
    ∃ J, FrameWindow r lo hi (K / 2) (K % 2 = 1) J := by
  classical
  by_cases hex : ∃ y i p, p < (eventLog r y i).length ∧ r.2.point.HonestAt y (evtTime r i) ∧
    lo ≤ evtTime r i ∧ evtTime r i ≤ hi
  · obtain ⟨x, i, p, hp, hx, hli, hih⟩ := hex
    let X := fgBeforeCall r x i p
    refine ⟨X.J, ?_⟩
    intro y j q hq' hy hlj hjh
    let Y := fgBeforeCall r y j q
    have data {S : Goldilocks.Store (Family.params (Reads.atCut r y j)).toParams
        (epbsAC (Family.params (Reads.atCut r y j))).Payload}
        (h : 2 * S.hmax + (if S.hmax = S.hj + 1 then 1 else 0) = K) :
        S.hmax = K / 2 ∧ (S.hmax = S.hj + 1 ↔ K % 2 = 1) := by
      split_ifs at h <;> omega
    obtain ⟨hYM, hYT⟩ := data (S := Y) (hkey y j q hq' hy hlj hjh)
    obtain ⟨hXM, hXT⟩ := data (S := X) (hkey x i p hp hx hli hih)
    refine ⟨hYM, hYT, fun ht => ?_⟩
    have hXtop := hXT.mpr ht
    have hYtop := hYT.mpr ht
    have hxs := fgBeforeCall_honestBlocks (p := p) hv (isCall_of_log_index hp).1 hx
    have hys := fgBeforeCall_honestBlocks (p := q) hv (isCall_of_log_index hq').1 hy
    have hJ : Y.hj = X.hj := by omega
    exact ProtocolBlocks.J_eq_of_cache_hj_eq_of_safe (reachable_fgBeforeCall y j q)
      (reachable_fgBeforeCall x i p) hcoh hys hxs hq
      (fun a b ⟨B,hB,ha⟩ ⟨C,hC,hb⟩ h => hsafe ⟨B,hys hB,ha⟩ ⟨C,hxs hC,hb⟩ h) hJ
  · by_cases hn : 0 < Fintype.card V
    · obtain ⟨y⟩ := Fintype.card_pos_iff.mp hn
      let S := Family.params (Reads.atCut r y 0)
      exact ⟨S.toParams.genesisBlock (epbsAC S).genesisPayload,
        fun y i p hp hy hl hh => (hex ⟨y,i,p,hp,hy,hl,hh⟩).elim⟩
    · exfalso
      have hzero : Fintype.card V = 0 := by omega
      have hpos := (Nat.zero_le _).trans_lt hq
      simp [hzero] at hpos

open Goldilocks in
/-- With the four possible pre-reset keys and one relay delay between attempts, some
window has a common FG frame. Window lengths may depend on the key of the attempt. -/
theorem exists_frameWindow_of_key_range (hv : (epbsSystem ep V).Valid r)
    (hcoh : Coherent (HonestBlocks r)) {H : Set (Fin (Fintype.card V))}
    (hq : Hᶜ.ncard < 2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    (hsafe : ∀ {a b},
      (∃ B ∈ HonestBlocks r, a ∈ B.fgPayload) → (∃ B ∈ HonestBlocks r, b ∈ B.fgPayload) →
      a.val ∈ H → ¬ FG.slashable a b)
    {lo z : Time} (hnet : NetService r g z) (hcatch : CatchRun r g (2 * r.1.ΔAC))
    (hc : max g 0 + 2 * r.1.ΔAC ≤ lo) (base : Nat) (len : Nat → Time)
    (hlen : ∀ k, 0 ≤ len k)
    (hrange : ∀ y i p, p < (eventLog r y i).length → r.2.point.HonestAt y (evtTime r i) →
      lo ≤ evtTime r i → evtTime r i < z →
      base ≤ (fgBeforeCall r y i p).hmax ∧ (fgBeforeCall r y i p).hmax ≤ base + 1)
    (hd : ∀ x y i j, IsCall r x i → IsCall r y j →
      r.2.point.HonestAt y (evtTime r j) → lo ≤ evtTime r i → evtTime r j < z →
      evtTime r i + r.1.ΔAC ≤ evtTime r j →
      deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j)
    (hz : lo + ∑ j ∈ Finset.range 4, (len (2 * base + j) + r.1.ΔAC) < z) :
    ∃ k, 2 * base ≤ k ∧ k ≤ 2 * base + 3 ∧ ∃ a,
      lo + r.1.ΔAC ≤ a ∧
      a + len k ≤ lo + ∑ j ∈ Finset.range (k - 2 * base + 1), (len (2 * base + j) + r.1.ΔAC) ∧
      ∃ J, FrameWindow r a (a + len k) (k / 2) (k % 2 = 1) J := by
  classical
  let mem (yp : V × Nat) (i : Nat) := yp.2 < (eventLog r yp.1 i).length ∧
    r.2.point.HonestAt yp.1 (evtTime r i)
  let key (yp : V × Nat) (i : Nat) :=
    let S := fgBeforeCall r yp.1 i yp.2
    2 * S.hmax + (if S.hmax = S.hj + 1 then 1 else 0)
  have range' : ∀ yp i, mem yp i → lo ≤ evtTime r i → evtTime r i < z →
      2 * base ≤ key yp i ∧ key yp i ≤ 2 * base + 3 := by
    intro yp i hx hli hiz
    obtain ⟨hlo, hhi⟩ := hrange yp.1 i yp.2 hx.1 hx.2 hli hiz
    dsimp only [key]
    split_ifs <;> omega
  have lag : ∀ xp yp i j, mem xp i → mem yp j → lo ≤ evtTime r i → evtTime r i < z →
      evtTime r i + r.1.ΔAC ≤ evtTime r j → evtTime r j < z → key xp i ≤ key yp j := by
    intro xp yp i j hx hy hli _ hij hjz
    have hix := isCall_of_log_index hx.1
    have hjy := isCall_of_log_index hy.1
    have ht : max g 0 + 2 * r.1.ΔAC ≤ evtTime r j := by
      linarith only [hc, hli, hij, r.1.ΔAC_pos]
    exact fgBeforeCall_key_le_of_service (p := xp.2) (q := yp.2) hv hcoh hq hsafe hnet hcatch
      hx.2 hix.1 hy.2 hjy hjz.le ht (hd xp.1 yp.1 i j hix hjy hy.2 hli hjz hij)
  obtain ⟨k, hk, hk', a, ha, hab, hkey⟩ := ProtocolBlocks.exists_const_window_seq_of_mem
    mem (evtTime r) key (2 * base) 3 len hlen r.1.ΔAC_pos.le range' lag hz
  exact ⟨k, hk, hk', a, ha, hab, frameWindow_of_constant_key hv hcoh hq hsafe
    (fun y i p hp hy hl hh => hkey (y,p) i ⟨hp,hy⟩ hl hh)⟩

/-- Shares signed no later than the snapshot by a snapshot-honest validator cannot
exceed the reset height, including signatures within the last event at the snapshot time. -/
theorem signed_height_le_at_resetCut {y i att}
    (hy : r.2.point.HonestAt y (resetCut r g)) (hs : SignAt r y i att)
    (ht : evtTime r i ≤ resetCut r g) : att.h ≤ resetHeight r g :=
  (signAt_height_le_post hs).trans
    ((hmax_mono_atCut y (sign_cut_le_endCut hs ht)).trans (hmax_at_resetCut_le_resetHeight hy))

open Goldilocks FGProjection.RunCuts in
private theorem height_one_sign_of_held (hv : (epbsSystem ep V).Valid r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    (hcut : resetCut r g ≤ r.2.horizon)
    {y i B} (hi : i < r.2.events.length)
    (hB : B ∈ (Reads.atCut r y (i + 1)).node.fg.tree)
    (hh : resetHeight r g + 1 < ((Reads.atCut r y (i + 1)).node.fg.σ B.root).h) :
    ∃ v j row, r.2.point.HonestAt v (max (resetCut r g) (evtTime r j)) ∧ SignAt r v j row ∧
      row.h = resetHeight r g + 1 ∧ evtTime r j ≤ evtTime r i := by
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  have hncard : Hᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    have he : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext k
      simp [H, EnvPoint.HonestAt]
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
      Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hq : Hᶜ.ncard < (Family.params (Reads.atCut r y (i + 1))).toParams.fg.q := by
    have hb : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
      exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
        linarith only [hfault])
    change Hᶜ.ncard < (2 * Fintype.card V + 2) / 3
    omega
  obtain ⟨C, hCB, row, hrow, hH, he⟩ := ProtocolBlocks.exists_honest_att_of_lt
    (reachable_atCut y (i + 1)) hq hB (resetHeight r g + 1) (by omega) hh
  have hC : C ∈ (Reads.atCut r y (i + 1)).node.fg.tree := by
    by_cases h : C = B
    · exact h.symm ▸ hB
    · exact (Anc.mem hCB h).1
  obtain ⟨j, hj, t, o, hsend, hrel, hmsg⟩ := signed_release_of_held_row hv hC hrow hH
  have hs' := signAt_of_release hsend hrel hmsg
  have time_eq {k : Nat} (hk : k < r.2.events.length) : evtTime r k = evTime r.2 k := by
    rw [evTime_of (List.getElem?_eq_getElem hk)]
    simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hk]
  have htj := time_eq (hj.trans_lt hi)
  have htime : evtTime r j ≤ evtTime r i := by rw [htj, time_eq hi]; exact evTime_mono r.2 hv hj
  have hle : evtTime r j ≤ r.2.horizon := htj.symm ▸ evTime_le_horizon r.2 hv j
  refine ⟨r.2.key row.val, j, row, ?_, hs', he, htime⟩
  exact fun hf => hH (r.2.faultyAt_mono (max_le hcut hle) hf)

/-- A signature above `H+1` proves a crossing on the signed entry's own chain. A
horizon-honest member of that crossing quorum released an `H+1` share no later than
the high signing event. No post-reset justification or drain-time rise is assumed. -/
theorem height_one_sign_of_crossing (hv : (epbsSystem ep V).Valid r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    (hcut : resetCut r g ≤ r.2.horizon)
    {y i att} (hs : SignAt r y i att) (hh : resetHeight r g + 1 < att.h) :
    ∃ v j row, r.2.point.HonestAt v (max (resetCut r g) (evtTime r j)) ∧ SignAt r v j row ∧
      row.h = resetHeight r g + 1 ∧ evtTime r j ≤ evtTime r i := by
  obtain ⟨B, hB, _, hBh⟩ := signAt_entry_post hs
  obtain ⟨_, hi, _⟩ := hs
  exact height_one_sign_of_held hv hfault hcut hi hB (hBh.symm ▸ hh)

/-- A high signature produces an exact-height reset candidate no later than its own event. -/
private theorem height_one_sign_of_high (hv : (epbsSystem ep V).Valid r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    (hcut : resetCut r g ≤ r.2.horizon)
    {y i att} (hy : r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)))
    (hs : SignAt r y i att) (hh : resetHeight r g < att.h) :
    ∃ v j row, r.2.point.HonestAt v (max (resetCut r g) (evtTime r j)) ∧ SignAt r v j row ∧
      row.h = resetHeight r g + 1 ∧ evtTime r j ≤ evtTime r i := by
  by_cases he : att.h = resetHeight r g + 1
  · exact ⟨y, i, att, hy, hs, he, le_rfl⟩
  · exact height_one_sign_of_crossing hv hfault hcut hs (by omega)

/-- Before the reset, a share by a signer honest at the snapshot and signing has height at
most the snapshot height. A strictly higher share needs no justification at its own height:
its chain already crossed `H+1`, and the crossing supplies an earlier share of that height. -/
theorem signed_height_le_before_reset {a : Time} (hr : IsReset r g a)
    (hv : (epbsSystem ep V).Valid r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    (hcut : resetCut r g ≤ r.2.horizon)
    {y i att} (hy : r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)))
    (hs : SignAt r y i att) (ht : evtTime r i < a) : att.h ≤ resetHeight r g := by
  by_contra! hh
  obtain ⟨v, j, row, hvj, hj, he, hjt⟩ := height_one_sign_of_high hv hfault hcut hy hs hh
  exact (not_le_of_gt (hjt.trans_lt ht)) (hr.2 v j row hvj hj he)

/-- Take the first event with a height-`H+1` signature, including when several signatures
share its timestamp. The valid event trace turns minimal event index into minimal time. -/
theorem exists_reset_le_of_height_one_sign (hv : (epbsSystem ep V).Valid r) {T : Time}
    (hex : ∃ y i att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) ∧
      SignAt r y i att ∧ att.h = resetHeight r g + 1 ∧ evtTime r i ≤ T) :
    ∃ a, IsReset r g a ∧ a ≤ T := by
  classical
  let P (i : Nat) := ∃ y att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) ∧
    SignAt r y i att ∧ att.h = resetHeight r g + 1
  obtain ⟨y, i, att, hy, hs, hh, ht⟩ := hex
  have hP : P i := ⟨y, att, hy, hs, hh⟩
  have hex' : ∃ j, P j := ⟨i, hP⟩
  have time_le {j k : Nat} {v row} (hjk : j ≤ k) (h : SignAt r v k row) :
      evtTime r j ≤ evtTime r k := by
    obtain ⟨_, hk, _⟩ := h
    have hcut : k + 1 ≤ r.2.events.length := hk
    exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (j + 1) (k + 1) (Nat.succ_le_succ hjk) hcut
  obtain ⟨w, row, hw, hsign, hheight⟩ := Nat.find_spec hex'
  refine ⟨evtTime r (Nat.find hex'), ⟨⟨w, Nat.find hex', row, hw, hsign, hheight, rfl⟩, ?_⟩,
    (time_le (Nat.find_min' hex' hP) hs).trans ht⟩
  intro v j row hv hj hh
  exact time_le (Nat.find_min' hex' (show P j from ⟨v, row, hv, hj, hh⟩)) hj

/-- Before a bounded reset exists, no node's FG cache can exceed `H+1`. The entry
attaining the cache maximum carries the crossing, even if nobody signs that entry. -/
theorem hmax_le_of_no_reset (hv : (epbsSystem ep V).Valid r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    (hcut : resetCut r g ≤ r.2.horizon) {y i T} (hi : i < r.2.events.length)
    (ht : evtTime r i ≤ T) (hn : ¬ ∃ a, IsReset r g a ∧ a ≤ T) :
    (Reads.atCut r y (i+1)).node.fg.hmax ≤ resetHeight r g + 1 := by
  by_contra! hh
  obtain ⟨_, _, _, _, _, ⟨B, hB, hBh⟩, _⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ _ (reachable_atCut (r := r) y (i+1))
  obtain ⟨v, j, row, hvj, hs, he, hjt⟩ :=
    height_one_sign_of_held hv hfault hcut hi hB (hBh.symm ▸ hh)
  exact hn (exists_reset_le_of_height_one_sign hv ⟨v, j, row, hvj, hs, he, hjt.trans ht⟩)

open Goldilocks in
/-- After snapshot relay and before any bounded reset, the actual call height has only
two possible values. The event may execute earlier store writes before this call. -/
theorem fgBeforeCall_height_range_of_no_reset (hv : (epbsSystem ep V).Valid r)
    (hcoh : Coherent (HonestBlocks r))
    (hsafe : ∀ {a b},
      (∃ B ∈ HonestBlocks r, a ∈ B.fgPayload) → (∃ B ∈ HonestBlocks r, b ∈ B.fgPayload) →
      r.2.point.HonestAt (r.2.key a.val) r.2.horizon → ¬ FG.slashable a b)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    {z : Time} (hnet : NetService r g z) (hcatch : CatchRun r g (2 * r.1.ΔAC))
    (hcut : 0 ≤ resetCut r g) (hcz : resetCut r g ≤ r.2.horizon)
    (hn : ¬ ∃ a, IsReset r g a ∧ a ≤ z)
    {y j p} (hy : r.2.point.HonestAt y (evtTime r j)) (hj : IsCall r y j)
    (hjz : evtTime r j ≤ z) (hcj : max g 0 + 2 * r.1.ΔAC ≤ evtTime r j)
    (hd : deadline r y j (max (resetCut r g) g) r.1.ΔAC ≤ evtTime r j) :
    resetHeight r g ≤ (fgBeforeCall r y j p).hmax ∧
      (fgBeforeCall r y j p).hmax ≤ resetHeight r g + 1 := by
  obtain ⟨hlo, hhi⟩ := hmax_bounds_fgBeforeCall (r := r) y j p
  exact ⟨(resetHeight_le_hmax_after_service hv hcoh hsafe hfault hnet hcatch hcut hcz
    hy hj hjz hcj hd).trans hlo, hhi.trans (hmax_le_of_no_reset hv hfault hcz hj.1 hjz hn)⟩

private theorem honestBlocks_subset_heldBlocks :
    HonestBlocks r ⊆ FGProjection.RunCuts.HeldBlocks r :=
  fun _ ⟨y, i, _, _, _, _, _, h⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, i, h⟩

theorem horizon_faults_below_intersection
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V) :
    ({k | r.2.point.HonestAt (r.2.key k) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
      2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V := by
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  change Hᶜ.ncard < _
  have he : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
    ext k
    simp [H, EnvPoint.HonestAt]
  have hcard : Hᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  rw [hcard]
  have hb : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
      linarith only [hfault])
  omega

open Goldilocks FGProjection.RunCuts in
/-- Search for a constant frame in the served pre-reset interval. The only possible
keys are the snapshot height or its successor, each with either top bit. -/
theorem exists_frameWindow_of_no_reset (hclean : CleanRun r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    {lo z : Time} (hnet : NetService r g z) (hcatch : CatchRun r g (2 * r.1.ΔAC))
    (hcut : max g 0 ≤ resetCut r g) (hcz : resetCut r g ≤ r.2.horizon)
    (hn : ¬ ∃ a, IsReset r g a ∧ a ≤ z)
    (hc : max g 0 + 2 * r.1.ΔAC ≤ lo) (hlo : resetCut r g + r.1.ΔAC ≤ lo)
    (hrest : ∀ y i, r.2.point.HonestAt y (evtTime r i) → IsCall r y i → evtTime r i ≤ z →
      ∀ w, lastRestart r y i = some w → w ≤ max g 0)
    (len : Nat → Time) (hlen : ∀ k, 0 ≤ len k)
    (hz : lo + ∑ j ∈ Finset.range 4, (len (2 * resetHeight r g + j) + r.1.ΔAC) < z) :
    let base := resetHeight r g
    ∃ k, 2 * base ≤ k ∧ k ≤ 2 * base + 3 ∧ ∃ a,
      lo + r.1.ΔAC ≤ a ∧
      a + len k ≤ lo + ∑ j ∈ Finset.range (k - 2 * base + 1), (len (2 * base + j) + r.1.ΔAC) ∧
      ∃ J, FrameWindow r a (a + len k) (k / 2) (k % 2 = 1) J := by
  obtain ⟨hv, hnc⟩ := hclean
  have hcoh := held_coherent r hv hnc honestBlocks_subset_heldBlocks
  have hsafe {a b} (ha : ∃ B ∈ HonestBlocks r, a ∈ B.fgPayload)
      (hb : ∃ B ∈ HonestBlocks r, b ∈ B.fgPayload)
      (hk : r.2.point.HonestAt (r.2.key a.val) r.2.horizon) : ¬ FG.slashable a b :=
    held_atts_not_slashable r hv honestBlocks_subset_heldBlocks ha hb hk
  have hq := horizon_faults_below_intersection hfault
  have deadline_le {y i τ} (hy : r.2.point.HonestAt y (evtTime r i)) (hi : IsCall r y i)
      (hiz : evtTime r i ≤ z) (ht : max g 0 ≤ τ) :
      deadline r y i τ r.1.ΔAC ≤ τ + r.1.ΔAC := by
    unfold deadline
    cases hw : lastRestart r y i with
    | none => exact le_rfl
    | some w => simp [max_eq_left ((hrest y i hy hi hiz w hw).trans ht)]
  apply exists_frameWindow_of_key_range hv hcoh hq hsafe hnet hcatch hc
    (resetHeight r g) len hlen _ _ hz
  · intro y i p hp hy hli hiz
    have hi := isCall_of_log_index hp
    have hT : max g 0 + 2 * r.1.ΔAC ≤ evtTime r i := hc.trans hli
    apply fgBeforeCall_height_range_of_no_reset hv hcoh hsafe hfault hnet hcatch
      ((le_max_right g 0).trans hcut) hcz hn hy hi hiz.le hT
    rw [max_eq_left ((le_max_left g 0).trans hcut)]
    exact (deadline_le hy hi hiz.le hcut).trans (hlo.trans hli)
  · intro x y i j _ hj hy hli hjz hij
    have hΔ := r.1.ΔAC_pos
    have ht : max g 0 ≤ evtTime r i := by linarith only [hc, hli, hΔ]
    rw [max_eq_left ((le_max_left g 0).trans ht)]
    exact (deadline_le hy hj hjz.le ht).trans hij

/-- Separate the reset search from its protocol-specific height facts: a bounded high
signature, crossing provenance, and the snapshot ceiling produce a bounded reset strictly
after the snapshot, even if its earliest event shares a timestamp with other signatures. -/
theorem exists_after_snapshot_reset_of_high (hv : (epbsSystem ep V).Valid r) {T : Time}
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    (hcut : resetCut r g ≤ r.2.horizon)
    (hex : ∃ y i att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) ∧
      SignAt r y i att ∧ resetHeight r g < att.h ∧ evtTime r i ≤ T) :
    ∃ a, IsReset r g a ∧ resetCut r g < a ∧ a ≤ T := by
  obtain ⟨y, i, att, hy, hs, hh, ht⟩ := hex
  obtain ⟨v, j, row, hvj, hj, he, hjt⟩ := height_one_sign_of_high hv hfault hcut hy hs hh
  obtain ⟨a, ha, hab⟩ := exists_reset_le_of_height_one_sign hv
    ⟨v, j, row, hvj, hj, he, hjt.trans ht⟩
  refine ⟨a, ha, ?_, hab⟩
  by_contra! hle
  obtain ⟨w, k, row', hw, hk, hh', hka⟩ := ha.1
  have ht' := hka.le.trans hle
  have := signed_height_le_at_resetCut ((max_eq_left ht') ▸ hw) hk ht'
  omega

open Goldilocks in
/-- The first reset signature supplies a high entry already held by its signer.
This seed does not assert justification or identify the opening's ancestry. -/
theorem reset_seed_at_signature {a : Time} (hr : IsReset r g a) :
    ∃ y i att B, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) ∧
      SignAt r y i att ∧ evtTime r i = a ∧ att.h = resetHeight r g + 1 ∧
      B ∈ (Reads.atCut r y (i+1)).node.fg.tree ∧ B.root = att.T ∧
      ((Reads.atCut r y (i+1)).node.fg.σ B.root).h = att.h := by
  obtain ⟨y, i, att, hy, hs, hh, ht⟩ := hr.1
  obtain ⟨B, hB, hroot, hheight⟩ := signAt_entry_post hs
  exact ⟨y, i, att, B, hy, hs, ht, hh, hB, hroot, hheight⟩

open Goldilocks in
/-- The reset seed precedes the protected slot, without claiming it is on the
opening proposal's line. -/
theorem reset_seed_before_opening {a : Time} {u : Nat} (hr : IsReset r g a)
    (ht : a < slotStart r u) :
    ∃ y i att B, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) ∧
      SignAt r y i att ∧ evtTime r i < slotStart r u ∧ att.h = resetHeight r g + 1 ∧
      B ∈ (Reads.atCut r y (i+1)).node.fg.tree ∧ B.root = att.T ∧
      ((Reads.atCut r y (i+1)).node.fg.σ B.root).h = att.h := by
  obtain ⟨y, i, att, B, hy, hs, hi, hh, hB, hroot, hheight⟩ := reset_seed_at_signature hr
  exact ⟨y, i, att, B, hy, hs, hi.symm ▸ ht, hh, hB, hroot, hheight⟩

open Goldilocks FGProjection.RunCuts in
/-- A carried high row backed by a horizon-honest signer has an actual signing
event at or after the reset, even when its carrier arrives much later. -/
theorem high_carried_row_signed_after_reset {a : Time} (hr : IsReset r g a)
    (hv : (epbsSystem ep V).Valid r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    (hcut : resetCut r g ≤ r.2.horizon) {y i B row} (hi : i < r.2.events.length)
    (hB : B ∈ (Reads.atCut r y (i + 1)).node.fg.tree) (hrow : row ∈ B.fgPayload)
    (hh : r.2.point.HonestAt (r.2.key row.val) r.2.horizon) (hhigh : resetHeight r g < row.h) :
    ∃ k ≤ i, SignAt r (r.2.key row.val) k row ∧ a ≤ evtTime r k := by
  obtain ⟨k, hk, t, o, hsend, hrel, hmsg⟩ := signed_release_of_held_row hv hB hrow hh
  have hs := signAt_of_release hsend hrel hmsg
  have htime : evtTime r k = evTime r.2 k := by
    have he := List.getElem?_eq_getElem (hk.trans_lt hi)
    rw [evTime_of he]
    simp only [evtTime, Model.Run.cutTime, he]
  have hhonest : r.2.point.HonestAt (r.2.key row.val) (max (resetCut r g) (evtTime r k)) :=
    fun hf => hh (r.2.faultyAt_mono (max_le hcut (htime.symm ▸ evTime_le_horizon r.2 hv k)) hf)
  refine ⟨k, hk, hs, ?_⟩
  by_contra! hka
  exact (not_le_of_gt hhigh) (signed_height_le_before_reset hr hv hfault hcut hhonest hs hka)

open Goldilocks in
/-- A chain crossing a height above the snapshot has a horizon-honest signed
carrier row. Classify by the signing time, not the carrier's slot or delivery time. -/
theorem high_crossing_signed_after_reset {a : Time} (hr : IsReset r g a)
    (hv : (epbsSystem ep V).Valid r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    (hcut : resetCut r g ≤ r.2.horizon) {y i p X h} (hi : i < r.2.events.length)
    (hX : X ∈ (fgBeforeCall r y i p).tree)
    (hhigh : resetHeight r g < h) (hcross : h < ((fgBeforeCall r y i p).σ X.root).h) :
    ∃ B, (fgBeforeCall r y i p).Anc B X ∧ ∃ row ∈ B.fgPayload,
      row.h = h ∧ r.2.point.HonestAt (r.2.key row.val) r.2.horizon ∧
      ∃ k ≤ i, SignAt r (r.2.key row.val) k row ∧ a ≤ evtTime r k := by
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  have hncard : Hᶜ.ncard = r.2.point.faultCount r.2.horizon := by
    have he : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext k
      simp [H, EnvPoint.HonestAt]
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have hq : Hᶜ.ncard < (Family.params (Reads.atCut r y i)).toParams.fg.q := by
    have hb : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
      exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
        linarith only [hfault])
    change Hᶜ.ncard < (2 * Fintype.card V + 2) / 3
    omega
  obtain ⟨B, hBX, row, hrow, hH, rfl⟩ := ProtocolBlocks.exists_honest_att_of_lt
    (reachable_fgBeforeCall y i p) hq hX h (by omega) hcross
  have hB : B ∈ (fgBeforeCall r y i p).tree := by
    by_cases h : B = X
    · exact h.symm ▸ hX
    · exact (Anc.mem hBX h).1
  exact ⟨B, hBX, row, hrow, rfl, hH,
    high_carried_row_signed_after_reset hr hv hfault hcut hi
      ((fgBeforeCall_tree_bounds y i p).2 hB) hrow hH hhigh⟩

open Goldilocks FGProjection.RunCuts in
/-- Low justification puts the reader's finalized block below an independently
held high witness, before any relay of that witness to the reader. -/
theorem reset_low_finality_at_call (hclean : CleanRun r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    {x y i j p q W} (hi : i < r.2.events.length) (hj : j < r.2.events.length)
    (hx : r.2.point.HonestAt x (evtTime r i)) (hy : r.2.point.HonestAt y (evtTime r j))
    (hW : W ∈ (fgBeforeCall r x i p).tree)
    (hhigh : resetHeight r g < ((fgBeforeCall r x i p).σ W.root).h)
    (hlow : (fgBeforeCall r y j q).hj ≤ resetHeight r g) :
    Anc (HonestBlocks r) (fgBeforeCall r y j q).F W := by
  obtain ⟨hv, hnc⟩ := hclean
  have hcoh := held_coherent r hv hnc honestBlocks_subset_heldBlocks
  have hq := horizon_faults_below_intersection hfault
  have hxs := fgBeforeCall_honestBlocks (p := p) hv hi hx
  have hys := fgBeforeCall_honestBlocks (p := q) hv hj hy
  have ha := ProtocolBlocks.F_anc_of_hj_lt_of_safe
    (reachable_fgBeforeCall y j q) (reachable_fgBeforeCall x i p) hcoh hys hxs hq
    (fun a b ⟨B, hB, ha⟩ ⟨C, hC, hb⟩ h =>
      held_atts_not_slashable r hv honestBlocks_subset_heldBlocks
        ⟨B, hys hB, ha⟩ ⟨C, hxs hC, hb⟩ h)
    hW (hlow.trans_lt hhigh)
  exact ha.mono hxs

end Consensus.EpbsGoldilocks

end
