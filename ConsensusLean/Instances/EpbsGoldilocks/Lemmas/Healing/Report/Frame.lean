module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Accountable.Results
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache

set_option linter.style.longFile 2200

/-! # The source of a logged healing report

The AC chooses in the payment-erased frame. The report contract names a
representative in the raw pre-call frame, not necessarily the erased beacon.
-/

public section

namespace Consensus.EpbsGoldilocks

/-- A PENDING candidate in the domain below an active fast lock is extended by the
actual report. It need not be a viable head, and the frame may change at other calls. -/
theorem toFG_extends_pending {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {t : Time} {B : Beacon sp.n} (hB : B ∈ Φ.tree) (hfin : Φ.tree.Finite)
    (hkey : Set.InjOn (fun X : Beacon sp.n => X.root) Φ.tree)
    (hjoin : AC.joined sp (eraseState A) t) (hchain : AC.LockChain (eraseFrame Φ) A)
    (hdom : AC.domain sp (eraseState A) (eraseFrame Φ) (eraseFrame Φ).tree ⟨B.root,.pending⟩)
    (hlock : ∃ l ∈ AC.live sp (eraseState A) (eraseFrame Φ) t, l.fast ∧
      sp.slot t ≤ l.slot + 2 ∧ Extends (eraseFrame Φ) ⟨B.root,.pending⟩ l.target) :
    ∃ R ∈ Φ.tree, ((epbsAC sp).toFG A Φ t).2 = some (eraseBlock R) ∧ Φ.Anc B R := by
  classical
  let Ψ := eraseFrame Φ
  let S := eraseState A
  let b : Node := ⟨B.root,.pending⟩
  let p := fun x => AC.domain sp S Ψ Ψ.tree x ∧
    ∃ l ∈ AC.live sp S Ψ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Ψ x l.target
  have hroot : Set.InjOn (fun X : Beacon sp.n => X.root) Ψ.tree := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ h
    exact congrArg eraseBlock (hkey hX hY h)
  have hfinite : Ψ.tree.Finite := hfin.image _
  have rooted (x : Node) (hx : p x) : ∃ X ∈ Ψ.tree, X.root = x.root := by
    obtain ⟨X, hX, hr, _⟩ := hx.1
    exact ⟨X, hX.1, hr⟩
  have hb : p b := ⟨hdom, hlock⟩
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hfinite hb rooted
  have hpm := (Confirmation.deepest_spec hm).1
  obtain ⟨l, hl, _, _, hbl⟩ := hlock
  obtain ⟨k, hk, _, _, hmk⟩ := hpm.2
  have hL : AC.LocksComparable Ψ (AC.live sp S Ψ t) :=
    AC.live_comparable_of_chain hroot (AC.lockChain_of_locks_eq (A := A) (B := S) rfl hchain)
  have hbm : Extends Ψ b m := Confirmation.extends_deepest hfinite hroot hm hb
    (AC.comparable_ancestors hroot
      ((AC.locksComparable_iff.mp hL) l hl k hk (AC.live_root hl) (AC.live_root hk)) hbl hmk)
  obtain ⟨E, hE, hEr, hBE⟩ := anc_of_extends hroot (B := eraseBlock B) (i := .pending)
    ⟨B, hB, rfl⟩ hbm
  have he : AC.beacon sp Ψ m = E := by
    have hs := Consensus.EpbsGoldilocks.AC.beacon_spec (sp := sp) (Φ := Ψ) (rooted m hpm)
    exact hroot hs.1 hE (hs.2.trans hEr.symm)
  obtain ⟨R, hR, hRe, hBR⟩ := anc_of_anc_erase hkey hB hBE
  refine ⟨R, hR, ?_, hBR⟩
  change (if AC.joined sp S t then (Confirmation.deepest Ψ p).map (AC.beacon sp Ψ) else none) = _
  rw [ite_eq_left hjoin, hm, Option.map_some, he, hRe]

/-- Read PENDING eligibility and the live lock in the report's frame, not the
regular update's frame. For an exact PENDING lock the viability witness suffices;
no FULL envelope or sample is needed. -/
theorem pending_live_of_viable_stored {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {B : Beacon sp.n} {s expiry : Nat}
    (hfin : Φ.tree.Finite) (hkey : Set.InjOn (fun X : Beacon sp.n => X.root) Φ.tree)
    (hB : B ∈ Φ.viableTree Φ.tree) (hl : (⟨⟨B.root,.pending⟩,s,true,expiry⟩ : Lock) ∈ A.locks)
    (hexp : sp.slot t ≤ expiry) (hslot : sp.slot t ≤ s + 2) :
    let Ψ := eraseFrame Φ
    let b : Node := ⟨B.root,.pending⟩
    AC.domain sp (eraseState A) Ψ Ψ.tree b ∧
      ∃ l ∈ AC.live sp (eraseState A) Ψ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧
        Extends Ψ b l.target := by
  intro Ψ b
  have hinj : Set.InjOn (fun X : Beacon sp.n => X.root) Ψ.tree := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ h
    exact congrArg eraseBlock (hkey hX hY h)
  obtain ⟨hBt, hFB, W, hWt, hWv, hBW⟩ := hB
  have hBe : eraseBlock B ∈ Ψ.tree := ⟨B, hBt, rfl⟩
  have hv : eraseBlock B ∈ Ψ.viableTree Ψ.tree :=
    ⟨hBe, anc_erase hFB, eraseBlock W, ⟨W, hWt, rfl⟩, ⟨W, hWv, rfl⟩, anc_erase hBW⟩
  have hd : AC.domain sp (eraseState A) Ψ Ψ.tree b := ⟨eraseBlock B, hv, rfl, Or.inl rfl⟩
  obtain ⟨l, hmem, hs, hfast, _, hpath⟩ := AC.exists_live (t := t) (hfin.image _) hinj
    (show (⟨b,s,true,expiry⟩ : Lock) ∈ (eraseState A).locks from hl) hexp
    ⟨eraseBlock B, hBe, rfl⟩ hd Relation.ReflTransGen.refl
  exact ⟨hd, l, hmem, hfast, hs ▸ hslot, hpath⟩

private theorem toFG_mem_erased_frame {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {B : Beacon sp.n}
    (h : ((epbsAC sp).toFG A Φ t).2 = some B) :
    B ∈ (eraseFrame Φ).tree := by
  classical
  simp only [epbsAC] at h
  split at h
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Confirmation.deepest] at hx
    split at hx
    · rename_i hBest
      cases hx
      obtain ⟨W, hW, hRoot, _⟩ := hBest.choose_spec.1.1
      have hExists : ∃ C ∈ (eraseFrame Φ).tree, C.root = hBest.choose.root :=
        ⟨W, hW.1, hRoot⟩
      simp only [AC.beacon, dite_eq_left hExists]
      exact hExists.choose_spec.1
    · contradiction
  · contradiction

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {y : V} {i p : Nat}
  {Φ : Frame (Fintype.card V)} {B : Beacon (Fintype.card V)}

/-- Read the selected descendant at this exact log index, without requiring FG to sign. -/
theorem report_entry_extends_pending
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ) (ht : ℓ.call = .toFG)
    (hB : B ∈ ℓ.frame.tree) (hf : ℓ.frame.tree.Finite)
    (hk : Set.InjOn (fun X : Beacon (Fintype.card V) => X.root) ℓ.frame.tree)
    (hU : ℓ.frame.tree ⊆ HonestBlocks r)
    (hready : let sp := Family.params (Reads.atCut r y i)
      let Ψ := eraseFrame ℓ.frame
      let A := eraseState e.acPre
      let t := evtTime r i
      let b : Node := ⟨B.root,.pending⟩
      AC.joined sp A t ∧ AC.LockChain Ψ e.acPre ∧ AC.domain sp A Ψ Ψ.tree b ∧
      ∃ l ∈ AC.live sp A Ψ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Ψ b l.target) :
    ∃ E R, ReportEntry r y i p ℓ.frame E ∧ R ∈ ℓ.frame.tree ∧ eraseBlock R = E ∧
      Goldilocks.Anc (HonestBlocks r) B R := by
  obtain ⟨hj, hchain, hd, hl⟩ := hready
  obtain ⟨R, hR, hreport, hBR⟩ := toFG_extends_pending hB hf hk hj hchain hd hl
  exact ⟨eraseBlock R, R, ⟨e, he, ℓ, hc, ht, rfl, hreport⟩, hR, rfl, hBR.mono hU⟩

open FGProjection.RunCuts in
private theorem postStore_honestBlocks (hv : (epbsSystem ep V).Valid r)
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i)) :
    (Reads.atCut r y (i+1)).node.fg.tree ⊆ HonestBlocks r := by
  intro C hC
  have htime {k : Nat} (hk : k < r.2.events.length) : evtTime r k = evTime r.2 k := by
    rw [evTime_of (List.getElem?_eq_getElem hk)]
    simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hk]
  refine ⟨y, i+1, evtTime r i, hi, ?_, ?_, hy, hC⟩
  · rw [htime hi]; exact evTime_nonneg r.2 hv i
  · intro k hk
    rw [htime (by omega), htime hi]
    exact evTime_mono r.2 hv (by omega)

private theorem reportStore_honestBlocks (hv : (epbsSystem ep V).Valid r)
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i)) :
    (fgBeforeCall r y i p).tree ⊆ HonestBlocks r :=
  (fgBeforeCall_tree_bounds y i p).2.trans (postStore_honestBlocks hv hi hy)

open Goldilocks FGProjection.RunCuts in
/-- The predecessor-height witness stays viable at every honest call in the window
that holds it. At a tight cut, the common justification must lie below it. -/
theorem isViable_of_frameWindow {lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hwindow : FrameWindow r lo hi M top J)
    (hclean : CleanRun r) (hp : p < (eventLog r y i).length)
    (hy : r.2.point.HonestAt y (evtTime r i)) (hl : lo ≤ evtTime r i) (hh : evtTime r i ≤ hi)
    (hB : B ∈ (fgBeforeCall r y i p).tree) :
    let st := fgBeforeCall r y i p
    M - 1 ≤ (st.σ B.root).h →
    (top → (st.σ B.root).h = M - 1 → Anc (HonestBlocks r) J B) → st.IsViable B := by
  intro st hprev hJ
  obtain ⟨hM, ht, hroot⟩ := hwindow y i p hp hy hl hh
  change st.hmax = M at hM
  have hr := reachable_fgBeforeCall (r := r) y i p
  apply (Store.isViable_iff st B).2
  rw [hM]
  by_cases hb : M ≤ (st.σ B.root).h
  · exact Or.inl hb
  have hpred : (st.σ B.root).h = M - 1 := by omega
  refine Or.inr ⟨by omega, ?_⟩
  by_cases htop : top
  · have hs := reportStore_honestBlocks (p := p) hclean.1 (isCall_of_log_index hp).1 hy
    have hcoh := held_coherent r hclean.1 hclean.2
      (S := HonestBlocks r) fun _ ⟨z, l, _, _, _, _, _, hz⟩ =>
        mem_heldBlocks.mpr ⟨z, l, hz⟩
    exact Or.inr ((hroot htop).symm ▸
      ProtocolBlocks.anc_of_anc_universe hr hcoh hs (hJ htop hpred) hB)
  · have hnot := mt ht.1 htop
    have hj := ProtocolBlocks.hj_lt_hmax_of_reachable hr
    change st.hmax ≠ st.hj + 1 at hnot
    change st.hj < st.hmax at hj
    exact Or.inl (by omega)

open Goldilocks FGProjection.RunCuts in
/-- A viable block from one call stays viable wherever it is held in the same
window. The cached justification is the same at both tight cuts. -/
theorem isViable_transfer_of_frameWindow {lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hwindow : FrameWindow r lo hi M top J)
    (hclean : CleanRun r) {x k q}
    (hq : q < (eventLog r x k).length) (hp : p < (eventLog r y i).length)
    (hx : r.2.point.HonestAt x (evtTime r k)) (hy : r.2.point.HonestAt y (evtTime r i))
    (hxl : lo ≤ evtTime r k) (hxh : evtTime r k ≤ hi)
    (hyl : lo ≤ evtTime r i) (hyh : evtTime r i ≤ hi)
    (hBx : B ∈ (fgBeforeCall r x k q).tree) (hBy : B ∈ (fgBeforeCall r y i p).tree)
    (hV : (fgBeforeCall r x k q).IsViable B) : (fgBeforeCall r y i p).IsViable B := by
  obtain ⟨hM, ht, hroot⟩ := hwindow x k q hq hx hxl hxh
  have hrx := reachable_fgBeforeCall (r := r) x k q
  have hry := reachable_fgBeforeCall (r := r) y i p
  have hsx := reportStore_honestBlocks (p := q) hclean.1 (isCall_of_log_index hq).1 hx
  have hsy := reportStore_honestBlocks (p := p) hclean.1 (isCall_of_log_index hp).1 hy
  have hcoh := held_coherent r hclean.1 hclean.2
    (S := HonestBlocks r) fun _ ⟨z, l, _, _, _, _, _, hz⟩ => mem_heldBlocks.mpr ⟨z, l, hz⟩
  have he := congrArg Goldilocks.FG.ChainState.h
    (ProtocolBlocks.σ_eq_of_mem hrx hry hcoh.1 hsx hsy hBx hBy)
  refine isViable_of_frameWindow hwindow hclean hp hy hyl hyh hBy ?_ ?_
  all_goals rcases (Store.isViable_iff (fgBeforeCall r x k q) B).1 hV with h | ⟨h, hg | ha⟩
  · omega
  · omega
  · omega
  · intro _ hpred
    have hj := ProtocolBlocks.hj_lt_hmax_of_reachable hrx
    omega
  · intro htop _
    have hT := ht.2 htop
    omega
  · intro htop _
    exact hroot htop ▸ Anc.mono hsx ha

open Goldilocks FGProjection.RunCuts in
/-- A viable witness in the window lies above the other call's floor, without
assuming that the other reader has received the witness yet. -/
theorem floor_anc_of_frameWindow {lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hwindow : FrameWindow r lo hi M top J)
    (hclean : CleanRun r) {x k q}
    (hq : q < (eventLog r x k).length) (hp : p < (eventLog r y i).length)
    (hx : r.2.point.HonestAt x (evtTime r k)) (hy : r.2.point.HonestAt y (evtTime r i))
    (hxl : lo ≤ evtTime r k) (hxh : evtTime r k ≤ hi)
    (hyl : lo ≤ evtTime r i) (hyh : evtTime r i ≤ hi)
    (hB : B ∈ (fgBeforeCall r x k q).tree) (hV : (fgBeforeCall r x k q).IsViable B)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V) :
    Anc (HonestBlocks r) (fgBeforeCall r y i p).F B := by
  obtain ⟨hMx, htx, hJx⟩ := hwindow x k q hq hx hxl hxh
  obtain ⟨hMy, hty, hJy⟩ := hwindow y i p hp hy hyl hyh
  have hrx := reachable_fgBeforeCall (r := r) x k q
  have hry := reachable_fgBeforeCall (r := r) y i p
  have hsx := reportStore_honestBlocks (p := q) hclean.1 (isCall_of_log_index hq).1 hx
  have hsy := reportStore_honestBlocks (p := p) hclean.1 (isCall_of_log_index hp).1 hy
  have hsub : HonestBlocks r ⊆ HeldBlocks r :=
    fun _ ⟨z, l, _, _, _, _, _, hz⟩ => mem_heldBlocks.mpr ⟨z, l, hz⟩
  have hcoh := held_coherent r hclean.1 hclean.2 hsub
  by_cases hlt : (fgBeforeCall r y i p).hj < ((fgBeforeCall r x k q).σ B.root).h
  · have ha := ProtocolBlocks.F_anc_of_hj_lt_of_safe hry hrx hcoh hsy hsx hmargin
      (fun a b ⟨C, hC, ha⟩ ⟨D, hD, hb⟩ hv =>
        held_atts_not_slashable r hclean.1 hsub ⟨C, hsy hC, ha⟩ ⟨D, hsx hD, hb⟩ hv) hB hlt
    exact Anc.mono hsx ha
  have hyJ := ProtocolBlocks.hj_lt_hmax_of_reachable hry
  rcases (Store.isViable_iff (fgBeforeCall r x k q) B).1 hV with h | ⟨h, hg | ha⟩
  · omega
  · have htop : top := hty.1 (by omega)
    have := htx.2 htop
    omega
  · have htop : top := hty.1 (by omega)
    have hFJ := (Store.cache_invariants _ _ _ _ hry).2.2.1
    exact (hJy htop ▸ Anc.mono hsy hFJ).trans (hJx htop ▸ Anc.mono hsx ha)

/-- Service strictly before the reader's event makes the anchor available at
every logged cut in that event, even before its first duty processes anything. -/
theorem held_at_close_of_served_block {g z : Time} {x k}
    (hnet : NetService r g z) (hx : r.2.point.HonestAt x (evtTime r k))
    (hB : AcceptAt r x k B ∨ OwnBlockAt r x k B)
    (hy : r.2.point.HonestAt y (evtTime r i)) (hp : p < (eventLog r y i).length)
    (hz : evtTime r i ≤ z)
    (hdeadline : deadline r y i (max (evtTime r k) g) r.1.ΔAC ≤ evtTime r i)
    (hfloor : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y i).node.fg.F B) :
    B ∈ (fgBeforeCall r y i p).tree := by
  obtain ⟨j, hji, ha, ht⟩ :=
    hnet.block x k B hx hB y i hy (isCall_of_log_index hp) hz hdeadline hfloor
  have hj : j < i := lt_of_le_of_ne hji fun h => (not_lt_of_ge hdeadline) (h ▸ ht)
  exact (fgBeforeCall_tree_bounds y i p).1 (held_atCut_mono y hj (accepted_mem_post ha))

private theorem healthy_deadline_le {g τ δ : Time} (hh : HealthyRun r g) :
    deadline r y i (max τ g) δ ≤ max τ (max g 0) + δ := by
  have h := Family.deadline_le (r := r) (y := y) (k := i) (τ := max τ g) (δ := δ)
    (S := max g 0) (fun j _ hj => by
      obtain ⟨t, ht⟩ := Family.restart_event hh.1.1 hj
      rw [Family.evtTime_of ht]
      exact restart_event_le_gst_of_healthy hh.1.1 hh.2.2 (List.mem_of_getElem? ht))
  simpa only [max_assoc, max_eq_right (le_max_left g 0)] using h

private theorem healthy_horizon_below_intersection {g : Time} (hh : HealthyRun r g) :
    ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
      2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V := by
  have he : ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ =
      r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
    ext v
    simp [EnvPoint.HonestAt]
  rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
  · have hf : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V :=
      hh.2.2.2.1.1
    have hb : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
      exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
        linarith only [hf])
    change r.2.point.faultCount r.2.horizon < _
    omega
  · rw [r.2.key.surjective.range_eq]
    exact Set.subset_univ _

open Goldilocks FGProjection.RunCuts in
/-- A close store below the anchor's seed height has its finalized tip on the
anchor's line, even before service has delivered the anchor to that store. -/
theorem close_floor_anc_of_low_justification {g : Time} {x : V} {k q : Nat}
    (hh : HealthyRun r g) (hq : q < (eventLog r x k).length)
    (hx : r.2.point.HonestAt x (evtTime r k))
    (hB : B ∈ (fgBeforeCall r x k q).tree)
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    (hheight : (fgBeforeCall r y i p).hj < ((fgBeforeCall r x k q).σ B.root).h) :
    Anc (HonestBlocks r) (fgBeforeCall r y i p).F B := by
  have hrx := reachable_fgBeforeCall (r := r) x k q
  have hry := reachable_fgBeforeCall (r := r) y i p
  have hsx := reportStore_honestBlocks (p := q) hh.1.1 (isCall_of_log_index hq).1 hx
  have hsy := reportStore_honestBlocks (p := p) hh.1.1 hi hy
  have hsub : HonestBlocks r ⊆ HeldBlocks r :=
    fun _ ⟨z, l, _, _, _, _, _, hz⟩ => mem_heldBlocks.mpr ⟨z, l, hz⟩
  have hcoh := held_coherent r hh.1.1 hh.1.2 hsub
  exact Anc.mono hsx (ProtocolBlocks.F_anc_of_hj_lt_of_safe hry hrx hcoh hsy hsx
    (healthy_horizon_below_intersection hh)
    (fun a b ⟨C, hC, ha⟩ ⟨D, hD, hb⟩ hv =>
      held_atts_not_slashable r hh.1.1 hsub ⟨C, hsy hC, ha⟩ ⟨D, hsx hD, hb⟩ hv) hB hheight)

open Goldilocks FGProjection.RunCuts in
/-- A high cached justification does not prevent delivery of the anchor if the
actual finalizing witness is still below the anchor's height. -/
theorem close_floor_anc_of_low_finalized {g : Time} {x : V} {k q : Nat}
    (hh : HealthyRun r g) (hq : q < (eventLog r x k).length)
    (hx : r.2.point.HonestAt x (evtTime r k))
    (hB : B ∈ (fgBeforeCall r x k q).tree)
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    {X : Beacon (Fintype.card V)} (hX : X ∈ (fgBeforeCall r y i p).tree)
    (hF : ((fgBeforeCall r y i p).σ X.root).F = (fgBeforeCall r y i p).F.root)
    (hheight : ((fgBeforeCall r y i p).σ X.root).hF < ((fgBeforeCall r x k q).σ B.root).h) :
    Anc (HonestBlocks r) (fgBeforeCall r y i p).F B := by
  have hrx := reachable_fgBeforeCall (r := r) x k q
  have hry := reachable_fgBeforeCall (r := r) y i p
  have hsx := reportStore_honestBlocks (p := q) hh.1.1 (isCall_of_log_index hq).1 hx
  have hsy := reportStore_honestBlocks (p := p) hh.1.1 hi hy
  have hsub : HonestBlocks r ⊆ HeldBlocks r :=
    fun _ ⟨z, l, _, _, _, _, _, hz⟩ => mem_heldBlocks.mpr ⟨z, l, hz⟩
  have hcoh := held_coherent r hh.1.1 hh.1.2 hsub
  have hFt := (Store.cache_invariants _ _ _ _ hry).1
  exact Anc.mono hsx (ProtocolBlocks.finalized_anc_of_safe hry hrx hcoh hsy hsx
    (healthy_horizon_below_intersection hh)
    (fun a b ⟨C, hC, ha⟩ ⟨D, hD, hb⟩ hv =>
      held_atts_not_slashable r hh.1.1 hsub ⟨C, hsy hC, ha⟩ ⟨D, hsx hD, hb⟩ hv)
    hX hFt hF.symm hB hheight)

open Goldilocks in
/-- The finalizing witness supplies a horizon-honest row with the exact cached
finality pair, independently of which block witnesses the cached justification. -/
theorem close_finality_row {g : Time} (hh : HealthyRun r g)
    {X : Beacon (Fintype.card V)} (hX : X ∈ (fgBeforeCall r y i p).tree)
    (hF : ((fgBeforeCall r y i p).σ X.root).F = (fgBeforeCall r y i p).F.root)
    (hpos : 1 ≤ ((fgBeforeCall r y i p).σ X.root).hF) :
    let st := fgBeforeCall r y i p
    ∃ C ∈ st.tree, ∃ a : FG.Att (Fintype.card V), a ∈ C.fgPayload ∧
      r.2.point.HonestAt (r.2.key a.val) r.2.horizon ∧
      a.fin = some ((st.σ X.root).hF, st.F.root) := by
  intro st
  let H : Set (Fin (Fintype.card V)) := {v | r.2.point.HonestAt (r.2.key v) r.2.horizon}
  have hm := healthy_horizon_below_intersection hh
  change Hᶜ.ncard < 2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V at hm
  obtain ⟨c, hc, -, hrows⟩ := ProtocolBlocks.held_chain (reachable_fgBeforeCall (r := r) y i p) hX
  obtain ⟨Q, hQ, hfinal⟩ := FG.FGParams.finalized_quorum _ hc hpos
  change Finset (Fin (Fintype.card V)) at Q
  change (2 * Fintype.card V + 2) / 3 ≤ Q.card at hQ
  have hhonest : ∃ v ∈ Q, v ∈ H := by
    by_contra! h
    have hcard := Set.ncard_le_ncard (show (↑Q : Set (Fin (Fintype.card V))) ⊆ Hᶜ from h)
    rw [Set.ncard_coe_finset] at hcard
    omega
  obtain ⟨v, hv, hvH⟩ := hhonest
  obtain ⟨a, ha, rfl, hfin⟩ := hfinal v hv
  obtain ⟨C, hC, -, haC⟩ := hrows a ha
  exact ⟨C, hC, a, haC, hvH, hF ▸ hfin⟩

open Goldilocks in
/-- A row that finalizes a positive height signs strictly above it. Use the
carrier's FG transition to read well-formedness even for older carried rows. -/
theorem close_finality_row_above {g : Time} (hh : HealthyRun r g)
    {X : Beacon (Fintype.card V)} (hX : X ∈ (fgBeforeCall r y i p).tree)
    (hF : ((fgBeforeCall r y i p).σ X.root).F = (fgBeforeCall r y i p).F.root)
    (hpos : 1 ≤ ((fgBeforeCall r y i p).σ X.root).hF) :
    let st := fgBeforeCall r y i p
    ∃ C ∈ st.tree, ∃ a : FG.Att (Fintype.card V), a ∈ C.fgPayload ∧
      r.2.point.HonestAt (r.2.key a.val) r.2.horizon ∧ ((st.σ X.root).hF < a.h) := by
  intro st
  have hr := reachable_fgBeforeCall (r := r) y i p
  obtain ⟨C, hC, a, ha, hhon, hfin⟩ := close_finality_row hh hX hF hpos
  have hpar : ∃ ρ, C.parent = some ρ := by
    rcases ((Store.accepted_tree _ _ _ _ hr).2.2.2 C hC).cases_tail with heq | ⟨D, -, hDC⟩
    · subst C
      exact (List.not_mem_nil ha).elim
    · exact ⟨D.root, hDC.2.2⟩
  obtain ⟨ρ, hρ⟩ := hpar
  obtain ⟨_, _, _, hstep⟩ := ProtocolBlocks.step_σ hr hC hρ
  have hwf := ((FG.FGParams.stateTransition_eq_some _).mp hstep).1.2 a ha
  exact ⟨C, hC, a, ha, hhon, hwf.1.2 ((st.σ X.root).hF, st.F.root) (by simp [hfin, st])⟩

open Goldilocks FGProjection.RunCuts in
/-- Serve the fixed anchor before the close and transfer its seed height to the
indexed call. The floor tests are separate from service: the event-start floor
controls delivery, and the consuming frame's floor controls candidacy. -/
theorem rooted_high_at_close_of_service {g z : Time} {x : V} {k q height : Nat}
    (hh : HealthyRun r g) (hq : q < (eventLog r x k).length)
    (hx : r.2.point.HonestAt x (evtTime r k))
    (hB : B ∈ (fgBeforeCall r x k q).tree)
    (hhigh : height ≤ ((fgBeforeCall r x k q).σ B.root).h)
    (ha : AcceptAt r x k B ∨ OwnBlockAt r x k B)
    (hp : p < (eventLog r y i).length) (hy : r.2.point.HonestAt y (evtTime r i))
    (hn : NetService r g z) (hz : evtTime r i ≤ z)
    (hd : max (evtTime r k) (max g 0) + r.1.ΔAC ≤ evtTime r i)
    (hstart : Anc (HonestBlocks r) (Reads.atCut r y i).node.fg.F B)
    (hframe : Anc (HonestBlocks r) (fgBeforeCall r y i p).F B) :
    B ∈ (Reads.atCut r y i).node.fg.toFrame.tree ∧
      B ∈ (fgBeforeCall r y i p).toFrame.tree ∧
      height ≤ ((fgBeforeCall r y i p).σ B.root).h := by
  obtain ⟨j, hji, haccept, htime⟩ :=
    hn.block x k B hx ha y i hy (isCall_of_log_index hp) hz
      ((healthy_deadline_le hh).trans hd) hstart
  have hj : j < i := lt_of_le_of_ne hji fun h =>
    (not_lt_of_ge ((healthy_deadline_le hh).trans hd)) (h ▸ htime)
  have hb₀ := held_atCut_mono y hj (accepted_mem_post haccept)
  have hby := (fgBeforeCall_tree_bounds y i p).1 hb₀
  have hs := reportStore_honestBlocks (p := p) hh.1.1 (isCall_of_log_index hp).1 hy
  have hs₀ := (fgBeforeCall_tree_bounds y i p).1.trans hs
  have hsx := reportStore_honestBlocks (p := q) hh.1.1 (isCall_of_log_index hq).1 hx
  have hcoh := held_coherent r hh.1.1 hh.1.2 (S := HonestBlocks r)
    fun _ ⟨v, l, _, _, _, _, _, hv⟩ => mem_heldBlocks.mpr ⟨v, l, hv⟩
  have hry := reachable_fgBeforeCall (r := r) y i p
  have hσ := ProtocolBlocks.σ_eq_of_mem (reachable_fgBeforeCall (r := r) x k q) hry
    hcoh.1 hsx hs hB hby
  exact ⟨⟨hb₀, ProtocolBlocks.anc_of_anc_universe (reachable_atCut y i) hcoh hs₀ hstart hb₀⟩,
    ⟨hby, ProtocolBlocks.anc_of_anc_universe hry hcoh hs hframe hby⟩, hσ ▸ hhigh⟩

open Goldilocks FGProjection.RunCuts in
/-- A high cached justification at the close is comparable with the anchor
if its witnessing signed row has already been put on the high-signature line. -/
theorem close_justification_of_high_line {g : Time} (hh : HealthyRun r g)
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    (hB : B ∈ (fgBeforeCall r y i p).tree)
    (hJ : resetHeight r g < (fgBeforeCall r y i p).hj)
    (hrelease : ∀ Y ∈ (fgBeforeCall r y i p).tree, ∀ a : FG.Att (Fintype.card V),
      a ∈ Y.fgPayload → r.2.point.HonestAt (r.2.key a.val) r.2.horizon →
      ∃ j < i, ∃ t o, r.2.SendsAt (r.2.key a.val) j t ∧ o ∈ r.2.releasesAt j ∧
        o.msg = .data (.fg a))
    (hline : HonestTargetsOnLineBefore r (resetHeight r g) B i) :
    Goldilocks.Compatible (fgBeforeCall r y i p).tree (fgBeforeCall r y i p).J B := by
  let st := fgBeforeCall r y i p
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  have hmargin := healthy_horizon_below_intersection hh
  have hq : Hᶜ.ncard < (Family.params (Reads.atCut r y i)).toParams.fg.q := by
    change Hᶜ.ncard < (2 * Fintype.card V + 2) / 3
    change Hᶜ.ncard < 2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V at hmargin
    omega
  have hr := reachable_fgBeforeCall (r := r) y i p
  obtain ⟨Y, hY, a, ha, haH, hah, hat⟩ := ProtocolBlocks.J_honest_att hr hq hJ
  have hsub := (fgBeforeCall_tree_bounds (r := r) y i p).2
  obtain ⟨j, hj, t, o, hsend, ho, hm⟩ := hrelease Y hY a ha haH
  have hJt : st.J ∈ st.tree := (Store.cache_invariants _ _ _ _ hr).2.1
  have hcmp := (honestTargetsOnLineBefore_iff.mp hline) j hj _ t o hsend ho haH a hm hah
    y (i + 1) (by omega) st.J (hsub hJt) hat.symm B (hsub hB) rfl
  have hs : st.tree ⊆ HonestBlocks r := reportStore_honestBlocks hh.1.1 hi hy
  have hs' := postStore_honestBlocks hh.1.1 hi hy
  have hcoh := held_coherent r hh.1.1 hh.1.2 (S := HonestBlocks r)
    fun _ ⟨v, l, _, _, _, _, _, hv⟩ => mem_heldBlocks.mpr ⟨v, l, hv⟩
  exact hcmp.imp (fun h => ProtocolBlocks.anc_of_anc_universe hr hcoh hs (h.mono hs') hB)
    (fun h => ProtocolBlocks.anc_of_anc_universe hr hcoh hs (h.mono hs') hJt)

/-- The final seed is strictly above reset height. If it is on the tight
frame's predecessor rung, that rung is the justified height and hence high. -/
theorem close_tight_justification_of_high_line {g : Time} (hh : HealthyRun r g)
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    (hB : B ∈ (fgBeforeCall r y i p).tree)
    (hseed : resetHeight r g + 1 ≤ ((fgBeforeCall r y i p).σ B.root).h)
    (hrelease : ∀ Y ∈ (fgBeforeCall r y i p).tree, ∀ a : Goldilocks.FG.Att (Fintype.card V),
      a ∈ Y.fgPayload → r.2.point.HonestAt (r.2.key a.val) r.2.horizon →
      ∃ j < i, ∃ t o, r.2.SendsAt (r.2.key a.val) j t ∧ o ∈ r.2.releasesAt j ∧
        o.msg = .data (.fg a))
    (hline : HonestTargetsOnLineBefore r (resetHeight r g) B i) :
    let st := fgBeforeCall r y i p
    st.hmax = st.hj + 1 → (st.σ B.root).h + 1 = st.hmax →
      Goldilocks.Compatible st.tree st.J B := by
  intro st htight hpred
  change resetHeight r g + 1 ≤ (st.σ B.root).h at hseed
  have hhigh : resetHeight r g < st.hj := by omega
  exact close_justification_of_high_line hh hi hy hB hhigh hrelease hline

open Goldilocks in
/-- Use the window's first indexed cut for the service test and its consuming
cut for the rooted, viable witness. The two cuts need not have the same floor. -/
theorem rooted_viable_at_close_of_service {g z lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hwindow : FrameWindow r lo hi M top J)
    (hh : HealthyRun r g) {x k q a u}
    (hq : q < (eventLog r x k).length) (hp : p < (eventLog r y i).length)
    (hx : r.2.point.HonestAt x (evtTime r k)) (hy : r.2.point.HonestAt y (evtTime r i))
    (hxl : lo ≤ evtTime r k) (hxh : evtTime r k ≤ hi)
    (hyl : lo ≤ evtTime r i) (hyh : evtTime r i ≤ hi)
    (hB : B ∈ (fgBeforeCall r x k q).tree) (hV : (fgBeforeCall r x k q).IsViable B)
    (hnet : NetService r g z) (hu : r.2.point.HonestAt u (evtTime r a))
    (ha : AcceptAt r u a B ∨ OwnBlockAt r u a B) (hz : evtTime r i ≤ z)
    (hd : max (evtTime r a) (max g 0) + r.1.ΔAC ≤ evtTime r i) :
    B ∈ (fgBeforeCall r y i p).toFrame.viableHeads := by
  have hclean := hh.1
  have hmargin := healthy_horizon_below_intersection hh
  have hpre : Anc (HonestBlocks r) (Reads.atCut r y i).node.fg.F B :=
    floor_anc_of_frameWindow hwindow hclean hq (show 0 < (eventLog r y i).length by omega)
      hx hy hxl hxh hyl hyh hB hV hmargin
  have hheld := held_at_close_of_served_block hnet hu ha hy hp hz
    ((healthy_deadline_le hh).trans hd) hpre
  have hfloor := floor_anc_of_frameWindow hwindow hclean hq hp hx hy hxl hxh hyl hyh hB hV hmargin
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hs := reportStore_honestBlocks (p := p) hclean.1 (isCall_of_log_index hp).1 hy
  have hcoh := FGProjection.RunCuts.held_coherent r hclean.1 hclean.2
    (S := HonestBlocks r) fun _ ⟨v, l, _, _, _, _, _, hv⟩ =>
      FGProjection.RunCuts.mem_heldBlocks.mpr ⟨v, l, hv⟩
  exact ⟨hheld, ProtocolBlocks.anc_of_anc_universe hr hcoh hs hfloor hheld,
    isViable_transfer_of_frameWindow hwindow hclean hq hp hx hy hxl hxh hyl hyh hB hheld hV⟩

open Goldilocks in
/-- The accepted proposal is served from its own block call. The immediately
following AC call supplies an actual post-admission cut in the height window. -/
theorem rooted_viable_at_close_of_signed_admission {g z lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hwindow : FrameWindow r lo hi M top J)
    (hh : HealthyRun r g) {x k q}
    {e : LogEntry (Family.params (Reads.atCut r x k))}
    (he : (eventLog r x k)[q]? = some e) (hcut : e.cut = .fg (.block B true))
    (hq : q + 1 < (eventLog r x k).length)
    (hx : r.2.point.HonestAt x (evtTime r k))
    (hp : p < (eventLog r y i).length) (hy : r.2.point.HonestAt y (evtTime r i))
    (hxl : lo ≤ evtTime r k) (hxh : evtTime r k ≤ hi)
    (hyl : lo ≤ evtTime r i) (hyh : evtTime r i ≤ hi)
    (hpred : (fgBeforeCall r x k q).hmax - 1 ≤ ((fgBeforeCall r x k (q + 1)).σ B.root).h)
    (hstrict : (fgBeforeCall r x k q).hj < ((fgBeforeCall r x k (q + 1)).σ B.root).h)
    (hnet : NetService r g z) (hz : evtTime r i ≤ z)
    (hd : max (evtTime r k) (max g 0) + r.1.ΔAC ≤ evtTime r i) :
    B ∈ (fgBeforeCall r y i p).toFrame.viableHeads := by
  let pre := fgBeforeCall r x k q
  let post := fgBeforeCall r x k (q + 1)
  have ha := fgBeforeCall_of_accepted_block he hcut
  obtain ⟨_, _, _, _, _, _, hblocks, _, _⟩ := Store.onBlock_fields ha
  have hB : B ∈ post.tree := by
    change post.blocks B.root = some B
    rw [hblocks, Function.update_self]
    rfl
  have hpost : post.hj < (post.σ B.root).h := by
    have hσ := ProtocolBlocks.hj_lt_h (reachable_fgBeforeCall (r := r) x k (q + 1)) hB
    obtain ⟨_, σ, _, _, _, _, _, hp⟩ := Store.onBlock_eq_some ha
    let mid := { pre with
      blocks := Function.update pre.blocks B.root (some B)
      σ := Function.update pre.σ B.root σ }
    change post = (mid.updateFinality σ).addAtts B.fgPayload at hp
    have hcache : post.hj = pre.hj ∨ post.hj = (post.σ B.root).hj := by
      have h := (Store.updateFinality_spec mid σ).2.2.2.2.1
      obtain ⟨_, hatts⟩ := Store.addAtts_eq (mid.updateFinality σ) B.fgPayload
      rw [hp, hatts]
      have hstate := (Store.updateFinality_spec mid σ).2.1
      rw [hstate]
      change (mid.updateFinality σ).hj = pre.hj ∨
        (mid.updateFinality σ).hj = (Function.update pre.σ B.root σ B.root).hj
      rw [Function.update_self]
      exact h.imp And.right fun h => h.2.1
    exact hcache.elim (fun h => h.symm ▸ hstrict) (fun h => h.symm ▸ hσ)
  rw [(hwindow x k q (by omega) hx hxl hxh).1] at hpred
  have hV := isViable_of_frameWindow hwindow hh.1 hq hx hxl hxh hB hpred (fun ht heq => by
    obtain ⟨hmax, htop, _⟩ := hwindow x k (q + 1) hq hx hxl hxh
    have h := htop.mpr ht
    change (fgBeforeCall r x k (q + 1)).hj < ((fgBeforeCall r x k (q + 1)).σ B.root).h at hpost
    exact (by omega : False).elim)
  have ha : AcceptAt r x k B := by
    exact ⟨(isCall_of_log_index hq).1, e, List.mem_of_getElem? he, hcut⟩
  exact rooted_viable_at_close_of_service hwindow hh hq hp hx hy hxl hxh hyl hyh
    hB hV hnet hx (Or.inl ha) hz hd

/-- A viable anchor in the replayed store, with its stored PENDING fast lock still
unexpired, supplies both the eligibility and report of the direct close branch. -/
theorem report_entry_of_viable_stored
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ) (ht : ℓ.call = .toFG)
    (hf : ℓ.frame = (fgBeforeCall r y i p).toFrame)
    (hv : (epbsSystem ep V).Valid r) (hy : r.2.point.HonestAt y (evtTime r i))
    (hB : B ∈ ℓ.frame.viableTree ℓ.frame.tree)
    {s expiry : Nat}
    (hl : (⟨⟨B.root, .pending⟩, s, true, expiry⟩ : Lock) ∈ e.acPre.locks) :
    let sp := Family.params (Reads.atCut r y i)
    let Ψ := eraseFrame ℓ.frame
    let A := eraseState e.acPre
    let t := evtTime r i
    let b : Node := ⟨B.root,.pending⟩
    sp.slot t ≤ expiry → sp.slot t ≤ s + 2 → AC.joined sp A t → AC.LockChain Ψ e.acPre →
    AC.domain sp A Ψ Ψ.tree b ∧
    (∃ l ∈ AC.live sp A Ψ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Ψ b l.target) ∧
    ∃ E R, ReportEntry r y i p ℓ.frame E ∧ R ∈ ℓ.frame.tree ∧ eraseBlock R = E ∧
      Goldilocks.Anc (HonestBlocks r) B R := by
  intro sp Ψ A t b hexp hslot hj hchain
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hTree := Goldilocks.Store.accepted_tree _ _ _ _ hr
  have hfin : ℓ.frame.tree.Finite := hf ▸ hTree.1.subset (fun _ h => h.1)
  have hkey : Set.InjOn (fun X : Beacon sp.n => X.root) ℓ.frame.tree := by
    rw [hf]
    exact fun _ hX _ hY => hTree.2.1.1 hX.1 hY.1
  have hU : ℓ.frame.tree ⊆ HonestBlocks r := by
    rw [hf]
    have hi := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
    exact fun _ hC => reportStore_honestBlocks hv hi hy hC.1
  obtain ⟨hd, hlock⟩ := pending_live_of_viable_stored hfin hkey hB hl hexp hslot
  exact ⟨hd, hlock, report_entry_extends_pending he hc ht hB.1 hfin hkey hU ⟨hj, hchain, hd, hlock⟩⟩

open Goldilocks in
/-- From the inputs at the actual midpoint cut, obtain a report by that reader.
The fast lock is read at the regular update and transported to `.toFG`. -/
theorem same_reader_report_of_close_inputs {g : Time} {s : Nat}
    (hh : HealthyRun r g) (hg : max g 0 ≤ slotStart r s)
    (hz : slotStart r (s + 1) + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hy : r.2.point.HonestAt y (slotStart r (s + 1) + 2 * r.1.ΔAC))
    (hclose : ∀ j q (e₀ e : LogEntry (Family.params (Reads.atCut r y j)))
      (ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
      r.2.events[j]? = some (.tick y (slotStart r (s + 1) + 2 * r.1.ΔAC)) →
      (eventLog r y j)[0]? = some e₀ → (eventLog r y j)[q]? = some e →
      e.cut = .ac ℓ → ℓ.call = .toFG →
      let st := fgBeforeCall r y j q
      let sp := Family.params (Reads.atCut r y j)
      B ∈ st.toFrame.viableHeads ∧
        ∃ expiry,
          (⟨⟨B.root, .pending⟩, s, true, expiry⟩ : Lock) ∈ e₀.acPost.locks ∧
          sp.slot (evtTime r j) ≤ expiry ∧ sp.slot (evtTime r j) ≤ s + 2) :
    ∃ j q Φ E R, ReportEntry r y j q Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      R ∈ HonestBlocks r ∧ evtTime r j = slotStart r (s + 1) + 2 * r.1.ΔAC ∧
      Anc (HonestBlocks r) B R ∧
      ∃ e expiry, (eventLog r y j)[q]? = some e ∧
        (⟨⟨B.root, .pending⟩, s, true, expiry⟩ : Lock) ∈ e.acPre.locks ∧ s + 1 ≤ expiry := by
  obtain ⟨j, q, e₀, e, ℓ, hj, h₀, he, -, hc, ht, hlocks, hf, hjoin, hchain⟩ :=
    CallLog.exists_healthy_close_attest hh hg hz hy
  have htime : evtTime r j = slotStart r (s + 1) + 2 * r.1.ΔAC := by
    simp only [evtTime, Model.Run.cutTime, hj, Model.Event.time]
  have hy' := htime.symm ▸ hy
  have hp := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨hV, expiry, hl, hle, hslot⟩ := hclose j q e₀ e ℓ hj h₀ he hc ht
  have hB : B ∈ (fgBeforeCall r y j q).toFrame.tree := ⟨hV.1, hV.2.1⟩
  have hBv : B ∈ ℓ.frame.viableTree ℓ.frame.tree := by
    rw [hf]
    exact ⟨hB, Anc.restrict .refl hB.2, B, hB, hV, .refl⟩
  have hl' := hlocks.symm ▸ hl
  obtain ⟨-, -, E, R, hrep, hR, hEr, hBR⟩ := report_entry_of_viable_stored he hc ht hf hh.1.1 hy'
    hBv hl' hle hslot hjoin hchain
  have hRt := (hf ▸ hR).1
  have hmid := (CallLog.eventLog_healthy_regular_close hh hg hj).1
  rw [htime] at hle
  exact ⟨j, q, ℓ.frame, E, R, hrep, hR, hEr,
    reportStore_honestBlocks hh.1.1 (isCall_of_log_index hp).1 hy' hRt, htime, hBR, e, expiry,
    he, hl', hmid ▸ hle⟩

/-- A successful report in a rooted raw frame has a raw representative above its floor. -/
theorem report_entry_in_rooted_frame (hΦ : ∀ R ∈ Φ.tree, Φ.Anc Φ.F R)
    (h : ReportEntry r y i p Φ B) :
    ∃ R ∈ Φ.tree, eraseBlock R = B ∧ Φ.Anc Φ.F R := by
  obtain ⟨_, _, ℓ, _, _, rfl, hsrc⟩ := h
  obtain ⟨R, hR, hErase⟩ := toFG_mem_erased_frame hsrc
  exact ⟨R, hR, hErase, hΦ R hR⟩

private theorem toFrame_root_anc {P : Goldilocks.Params} {ACP : Type}
    (fg : Goldilocks.Store P ACP) {R : Goldilocks.NodeBlock P ACP} (hR : R ∈ fg.toFrame.tree) :
    fg.toFrame.Anc fg.toFrame.F R :=
  Goldilocks.Anc.restrict .refl hR.2

namespace CallLog

open Family
open Goldilocks (ACLabel)

variable {pp : Model.Public}

/-- Rootedness is local to the FG store of each AC cut (an FG block cut can precede it). -/
private def RootedAC {sp : Goldilocks.AC.ACParams} (es : List (LogEntry sp)) : Prop :=
  ∀ e ∈ es, ∀ ℓ, e.cut = .ac ℓ → ∀ R ∈ ℓ.frame.tree, ℓ.frame.Anc ℓ.frame.F R

private theorem RootedAC.nil {sp : Goldilocks.AC.ACParams} : RootedAC ([] : List (LogEntry sp)) :=
  fun _ h => (List.not_mem_nil h).elim

private theorem RootedAC.append {sp : Goldilocks.AC.ACParams} {es fs : List (LogEntry sp)}
    (he : RootedAC es) (hf : RootedAC fs) : RootedAC (es ++ fs) := by
  intro e h
  exact (List.mem_append.mp h).elim (he e) (hf e)

private theorem rooted_entries (L : Local ep pp) (o : Origin pp.n) (out)
    (h : ∀ ℓ : ACLabel (epbsAC (params L)), Goldilocks.Cut.ac ℓ ∈ out.2 →
      ∃ fg, ℓ.frame = Goldilocks.Store.toFrame fg) : RootedAC (entries L o out) := by
  intro e hm ℓ he R hR
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
  simp only at he
  subst c
  obtain ⟨fg, hfg⟩ := h ℓ hc
  rw [hfg] at hR ⊢
  exact toFrame_root_anc fg hR

private theorem rooted_onMessage (L : Local ep pp) (o : Origin pp.n) (m) :
    RootedAC (entries L o (Goldilocks.Node.onMessage L.key L.node L.time m)) := by
  apply rooted_entries
  simp only [Goldilocks.Node.onMessage, Goldilocks.Node.acCall, List.mem_singleton,
    Goldilocks.Cut.ac.injEq]
  intro ℓ h
  subst ℓ
  exact ⟨L.node.fg, rfl⟩

private theorem rooted_onBlock (L : Local ep pp) (o : Origin pp.n) (B) :
    RootedAC (entries L o (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  classical
  apply rooted_entries
  simp only [Goldilocks.Node.onBlock]
  split
  · intro _ h
    cases h
  · split
    · simp
    · rename_i fg _
      simp only [Goldilocks.Node.acCall, List.mem_cons, List.not_mem_nil, or_false,
        Goldilocks.Cut.ac.injEq, reduceCtorEq, false_or]
      intro ℓ h
      subst ℓ
      exact ⟨fg, rfl⟩

private theorem rooted_ingestLog (L : Local ep pp) (o : Wire.Object pp.n) (ds)
    (origin : Origin pp.n) : RootedAC (ingestLog L o ds origin).2 := by
  classical
  unfold ingestLog
  split; · exact .nil
  split; · exact .nil
  split; · exact .nil
  split; · exact .nil
  cases hm : o.msg with
  | data b =>
    cases b with
    | ac m =>
      dsimp only
      split
      · exact rooted_onMessage _ _ _
      · exact .nil
    | fg a =>
      dsimp only
      split
      · apply rooted_entries
        simp [Goldilocks.Node.onAttestation]
      · exact .nil
    | forwarded | forward | messageForward => exact .nil
  | item i =>
    dsimp only
    split
    · split
      · erw [apply_ite Prod.snd, ite_self]
        exact rooted_onBlock _ _ _
      · exact .nil
    · exact .nil

private theorem rooted_retryLog (k : Nat) (L : Local ep pp) : RootedAC (retryLog k L).2 := by
  induction k generalizing L with
  | zero => exact .nil
  | succ k ih =>
    unfold retryLog
    split
    · exact .nil
    · exact (rooted_ingestLog _ _ _ _).append (ih _)

private theorem RootedAC.foldLog {α β : Type} {sp : Goldilocks.AC.ACParams}
    {f : β → α → β × List (LogEntry sp)} (hf : ∀ b a, RootedAC (f b a).2)
    (b : β) (xs : List α) : RootedAC (CallLog.foldLog f b xs).2 := by
  suffices ∀ (start : β × List (LogEntry sp)), RootedAC start.2 →
      RootedAC (xs.foldl (fun u x => ((f u.1 x).1, u.2 ++ (f u.1 x).2)) start).2 from
    this (b, []) .nil
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih => exact fun start h => ih _ (h.append (hf start.1 a))

private theorem rooted_processLog (L : Local ep pp) (o : Wire.Object pp.n) (ds)
    (origin : Origin pp.n) : RootedAC (processLog L o ds origin).2 := by
  unfold processLog
  apply RootedAC.foldLog
  intro u x
  exact (rooted_ingestLog u x ds origin).append (rooted_retryLog _ _)

private theorem rooted_recordOwnLog (L : Local ep pp) (o : Wire.Object pp.n) (ds d) :
    RootedAC (recordOwnLog L o ds d).2 := by
  classical
  unfold recordOwnLog
  dsimp only
  generalize ha : ingestLog (noteProposals L [o] ds) o ds (.own d o true) = a
  have h : RootedAC a.2 := ha ▸ rooted_ingestLog _ _ _ _
  generalize hb : retryLog (if L.atTick then 0 else (release a.1).pending.length) (release a.1) = b
  have hr : RootedAC b.2 := hb ▸ rooted_retryLog _ _
  split
  · rename_i e _
    by_cases hObs : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
        ∃ B u, (B,u) ∈ b.1.node.ac.blocks ∧ e.Binds B id
    · rw [ite_eq_left hObs]
      exact (((h.append hr).append (rooted_onMessage b.1 _ _)).append (rooted_retryLog _ _))
    · rw [ite_eq_right hObs]
      exact h.append hr
  · exact h.append hr

private theorem rooted_actLog (L : Local ep pp) (d : Duty) : RootedAC (actLog L d).2 := by
  classical
  cases d with
  | retry => exact rooted_retryLog _ _
  | receive t =>
    simp only [actLog]
    apply RootedAC.foldLog
    exact fun _ _ => rooted_processLog _ _ _ _
  | tick t =>
    apply rooted_entries
    simp only [Goldilocks.Node.acCall, List.mem_singleton, Goldilocks.Cut.ac.injEq]
    rintro ℓ rfl
    exact ⟨L.node.fg, rfl⟩
  | propose s =>
    have h : RootedAC (entries L (.duty (.propose s))
        ((Goldilocks.Node.acProposal L.node L.time).1,
          [(Goldilocks.Node.acProposal L.node L.time).2.1])) := by
      apply rooted_entries
      simp only [Goldilocks.Node.acProposal, List.mem_singleton, Goldilocks.Cut.ac.injEq]
      rintro ℓ rfl
      exact ⟨L.node.fg, rfl⟩
    simp only [actLog]
    split <;> exact h
  | offer s => exact .nil
  | release => exact .nil
  | attest =>
    have h : RootedAC (entries L (.duty .attest)
        ((Goldilocks.Node.acToFG L.node L.time).1,
          [(Goldilocks.Node.acToFG L.node L.time).2.1])) := by
      apply rooted_entries
      simp only [Goldilocks.Node.acToFG, List.mem_singleton, Goldilocks.Cut.ac.injEq]
      rintro ℓ rfl
      exact ⟨L.node.fg, rfl⟩
    simp only [actLog]
    split
    · exact .nil
    · split
      · exact h
      · split <;> exact h.append (by simp [RootedAC])

variable {W : Type} [Fintype W] {E : Env W} (ρ : Model.Run (epbsFamily ep) E)

private theorem rooted_releaseAllLog (y : W) (d : Option Duty) (nd : EngineNode ep E) (cs) :
    RootedAC (releaseAllLog ρ y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact .nil
  | cons c cs ih =>
    unfold releaseAllLog
    dsimp only
    split
    · exact (rooted_recordOwnLog _ _ _ _).append (ih _)
    · exact ih _

private theorem rooted_runDutiesLog (y : W) (nd : EngineNode ep E) (ds) :
    RootedAC (runDutiesLog ρ y nd ds).2 := by
  unfold runDutiesLog
  apply RootedAC.foldLog
  intro u d
  simp only [dutyStepLog]
  split
  · exact (rooted_actLog _ _).append (rooted_releaseAllLog ρ _ _ _ _)
  · exact .nil

private theorem rooted_eventLog (r : (epbsSystem ep V).Run) (y : V) (i : Nat) :
    RootedAC (eventLog r y i) := by
  classical
  unfold eventLog
  split
  · split
    · simp only [tickLog]
      split
      · exact (rooted_runDutiesLog r.2 _ _ _).append (rooted_releaseAllLog r.2 _ _ _ _)
      · exact .nil
    · exact .nil
  · split
    · exact (rooted_runDutiesLog r.2 _ _ _).append (rooted_releaseAllLog r.2 _ _ _ _)
    · exact .nil
  · split
    · apply rooted_entries
      simp only [Goldilocks.Node.restart, Goldilocks.Node.acCall, List.mem_singleton,
        Goldilocks.Cut.ac.injEq]
      rintro ℓ rfl
      exact ⟨_, rfl⟩
    · exact .nil
  · exact .nil

end CallLog

/-- Every actual report names a projected representative of a beacon above the floor of its
own pre-call frame; no assumptions on synchrony or honest quorum sizes are needed. -/
theorem report_in_frame : ReportInFrame r y i := by
  intro p Φ B h
  obtain ⟨e, he, ℓ, hcut, hcall, rfl, hsrc⟩ := h
  exact report_entry_in_rooted_frame
    (CallLog.rooted_eventLog r y i e (List.mem_of_getElem? he) ℓ hcut)
    ⟨e, he, ℓ, hcut, hcall, rfl, hsrc⟩

/-- A successful proposal's erased head has a raw representative above the same
call's finalized floor. This includes the walk's fallback to that floor. -/
theorem proposal_head_in_frame {e : LogEntry (Family.params (Reads.atCut r y i))}
    (he : e ∈ eventLog r y i)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (hc : e.cut = .ac ℓ) (hF : ℓ.frame.F ∈ ℓ.frame.tree) {d h}
    (hd : ((epbsAC (Family.params (Reads.atCut r y i))).proposal
        e.acPre ℓ.frame (evtTime r i)).2 = some (d, h)) :
    ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ ℓ.frame.Anc ℓ.frame.F D := by
  classical
  change (AC.proposal _ (eraseState e.acPre) (eraseFrame ℓ.frame) (evtTime r i)).2 = _ at hd
  unfold AC.proposal at hd
  split at hd
  · simp at hd
  have hhead : d.head = AC.beacon _ (eraseFrame ℓ.frame)
      (AC.walk _ (eraseState e.acPre) (eraseFrame ℓ.frame) (evtTime r i) true).2.1 :=
    (congrArg (fun u => u.1.head) (Option.some.inj hd)).symm
  rw [hhead]
  unfold AC.beacon
  split
  · rename_i hroot
    obtain ⟨D, hD, hEq⟩ := hroot.choose_spec.1
    exact ⟨D, hD, hEq, CallLog.rooted_eventLog r y i e he ℓ hc D hD⟩
  · exact ⟨ℓ.frame.F, hF, rfl, .refl⟩

open Goldilocks in
/-- Once a report source lies below a later call's finalized floor, the walk
extends it regardless of the live lock or selected payload status. -/
theorem proposal_head_of_report_below_floor (hv : (epbsSystem ep V).Valid r)
    (hy : r.2.point.HonestAt y (evtTime r i))
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hf : ℓ.frame = (fgBeforeCall r y i p).toFrame)
    (hB : Anc (HonestBlocks r) B ℓ.frame.F) {d h}
    (hd : ((epbsAC (Family.params (Reads.atCut r y i))).proposal
        e.acPre ℓ.frame (evtTime r i)).2 = some (d, h)) :
    ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧ Anc (HonestBlocks r) B D := by
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hF : ℓ.frame.F ∈ ℓ.frame.tree := by
    rw [hf]
    exact ⟨(Store.cache_invariants _ _ _ _ hr).1, .refl⟩
  obtain ⟨D, hD, hDe, hFD⟩ := proposal_head_in_frame (List.mem_of_getElem? he) hc hF hd
  have hi := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hs : ℓ.frame.tree ⊆ HonestBlocks r := by
    intro C hC
    exact reportStore_honestBlocks hv hi hy (hf ▸ hC).1
  exact ⟨D, hD, hDe, hs hD, hB.trans (Anc.mono hs hFD)⟩

open Goldilocks in
/-- When a held report source is below the anchor after the proposer's unlock,
the actual proposal preserves it, regardless of the scored walk's endpoint. -/
theorem proposal_head_of_report_below_unlocked_anchor (hv : (epbsSystem ep V).Valid r)
    (hy : r.2.point.HonestAt y (evtTime r i))
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e)
    (hf : ℓ.frame = (fgBeforeCall r y i p).toFrame)
    (hB : B ∈ ℓ.frame.tree) {d h}
    (hd : ((epbsAC (Family.params (Reads.atCut r y i))).proposal
        e.acPre ℓ.frame (evtTime r i)).2 = some (d, h))
    (hAnchor :
      let sp := Family.params (Reads.atCut r y i)
      let Φ := eraseFrame ℓ.frame
      let A := eraseState e.acPre
      let t := evtTime r i
      let U := AC.unlock sp A Φ t (AC.views sp A Φ t true) (sp.slot t - 1)
      Extends Φ ⟨B.root, .pending⟩ (AC.anchor sp U Φ t)) :
    ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧ Anc (HonestBlocks r) B D := by
  classical
  let sp := Family.params (Reads.atCut r y i)
  let Φ := eraseFrame ℓ.frame
  let A := eraseState e.acPre
  let t := evtTime r i
  let U := AC.unlock sp A Φ t (AC.views sp A Φ t true) (sp.slot t - 1)
  let a := AC.anchor sp U Φ t
  let x := (AC.walk sp A Φ t true).2.1
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hF : Φ.F ∈ Φ.tree := by
    change (eraseFrame ℓ.frame).F ∈ (eraseFrame ℓ.frame).tree
    rw [hf]
    exact AC.erase_F_mem hr
  obtain ⟨ha, har⟩ := AC.beacon_spec (sp := sp) (Φ := Φ) (AC.anchor_root (A := U) (t := t) hF)
  have hw : Extends Φ a x := by
    rw [← show (⟨(AC.beacon sp Φ a).root, a.status⟩ : Node) = a by rw [har]]
    exact headWalk_extends a (sp.slot t) (AC.views sp A Φ t true) (AC.views sp A Φ t true)
      (AC.splitCount sp A Φ (sp.slot t) true) _ A.holds Φ.tree.ncard (AC.beacon sp Φ a) a.status ha
  have hinj : Set.InjOn (fun C : Beacon sp.n => C.root) Φ.tree := by
    change Set.InjOn (fun C : Beacon sp.n => C.root) (eraseFrame ℓ.frame).tree
    rw [hf]
    exact AC.erase_injOn hr
  obtain ⟨E, hE, hEx, hBE⟩ := anc_of_extends hinj (B := eraseBlock B) ⟨B, hB, rfl⟩
    (hAnchor.trans hw)
  have hhead : d.head = AC.beacon sp Φ x := by
    change (AC.proposal sp A Φ t).2 = _ at hd
    unfold AC.proposal at hd
    split at hd
    · simp at hd
    · exact (congrArg (fun u => u.1.head) (Option.some.inj hd)).symm
  have hraw : Set.InjOn (fun C : Beacon sp.n => C.root) ℓ.frame.tree := by
    rw [hf]
    exact (Store.accepted_tree _ _ _ _ hr).2.1.1.mono fun _ h => h.1
  obtain ⟨D, hD, hDE, hBD⟩ := anc_of_anc_erase hraw hB hBE
  obtain ⟨hEd, hrEd⟩ := AC.beacon_spec (sp := sp) (Φ := Φ) ⟨E, hE, hEx⟩
  have hs : ℓ.frame.tree ⊆ HonestBlocks r := fun C hC => reportStore_honestBlocks hv
    (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1 hy (hf ▸ hC).1
  exact ⟨D, hD, hDE.trans ((hinj hEd hE (hrEd.trans hEx.symm)).symm.trans hhead.symm), hs hD,
    Anc.mono hs hBD⟩

open Goldilocks in
/-- The part of `report_follow` not discharged by finality: a later proposer
must preserve the midpoint report while its finalized floor does not cover it. -/
structure FollowAboveFinality (r : (epbsSystem ep V).Run) (g b : Time) (s₀ N : Nat)
    (M : Nat) (top : Prop) (J : Beacon (Fintype.card V)) : Prop where
  follow : HealthyRun r g → NetService r g b → CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon →
    FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
    ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
    ∀ y j p Φ E R, r.2.point.HonestAt y (evtTime r j) →
    evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC →
    ReportEntry r y j p Φ E → R ∈ Φ.tree → eraseBlock R = E →
    R ∈ HonestBlocks r → Anc (HonestBlocks r) B R →
    (∃ e expiry, (eventLog r y j)[p]? = some e ∧
      (⟨⟨B.root, .pending⟩, B.slot, true, expiry⟩ : Lock) ∈ e.acPre.locks ∧ B.slot + 1 ≤ expiry) →
    ∀ w k q e ℓ, r.2.point.HonestAt w (evtTime r k) →
    (eventLog r w k)[q]? = some e → e.cut = .ac ℓ → ℓ.call = .proposal →
    ℓ.frame = (fgBeforeCall r w k q).toFrame →
    ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
      e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
    slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
    ¬ Anc (HonestBlocks r) R ℓ.frame.F →
    ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧ Anc (HonestBlocks r) R D

open Goldilocks in
/-- When a tight frame's justified entry is comparable with the anchor, either
the anchor is viable (possibly below a viable `J`) or the store crossed its next height. -/
private theorem close_viable_or_crossed {P : Goldilocks.Params} {ACP : Type} {genesis : ACP}
    {st : Store P ACP} {X : NodeBlock P ACP} (hr : st.Reachable genesis)
    (hX : X ∈ st.toFrame.tree)
    (hJ : st.hmax = st.hj + 1 → (st.σ X.root).h + 1 = st.hmax →
      Goldilocks.Compatible st.tree st.J X) :
    X ∈ st.toFrame.viableTree st.toFrame.tree ∨
      ∃ W ∈ st.tree, (st.σ X.root).h + 1 < (st.σ W.root).h := by
  obtain ⟨_, hJt, _, _, _, ⟨C, hC, hCh⟩, _⟩ :=
    Store.cache_invariants _ _ _ _ hr
  have finish {Y : NodeBlock P ACP} (hY : Y ∈ st.tree) (ha : st.Anc X Y) (hv : st.IsViable Y) :
      X ∈ st.toFrame.viableTree st.toFrame.tree :=
    ⟨hX, Anc.restrict .refl hX.2, Y, ⟨hY, hX.2.trans ha⟩, ⟨hY, hX.2.trans ha, hv⟩,
      Anc.restrict hX.2 ha⟩
  by_cases htop : st.hmax ≤ (st.σ X.root).h
  · exact Or.inl (finish hX.1 .refl (Or.inl htop))
  by_cases hlow : (st.σ X.root).h + 1 < st.hmax
  · exact Or.inr ⟨C, hC, hCh ▸ hlow⟩
  have hx : (st.σ X.root).h + 1 = st.hmax := by omega
  by_cases hgap : st.hj + 1 < st.hmax
  · exact Or.inl (finish hX.1 .refl (Or.inr ⟨hx, Or.inl hgap⟩))
  have htight : st.hmax = st.hj + 1 := by
    have := ProtocolBlocks.hj_lt_hmax_of_reachable hr
    omega
  rcases hJ htight hx with hJX | hXJ
  · exact Or.inl (finish hX.1 .refl (Or.inr ⟨hx, Or.inr hJX⟩))
  · have hJhigh := Healing.h_le_of_store_anc hr hXJ
    have hJv : st.IsViable st.J := by
      by_cases h : st.hmax ≤ (st.σ st.J.root).h
      · exact Or.inl h
      · exact Or.inr ⟨by omega, Or.inr .refl⟩
    exact Or.inl (finish hJt hXJ hJv)

open Goldilocks in
/-- Reverse-index a higher signature to its own report. The comparability input is
at the signed target (the FG entry), not at the beacon the AC reported. A strict
height inequality rules out the entry being below the anchor. -/
theorem report_of_higher_sign {x : V} {k : Nat} {a : Goldilocks.FG.Att (Fintype.card V)}
    (hclean : CleanRun r) (hx : r.2.point.HonestAt x (evtTime r k))
    (hy : r.2.point.HonestAt y (evtTime r i)) (hi : i < r.2.events.length)
    (hB : B ∈ (fgBeforeCall r y i p).tree) (hhigh : ((fgBeforeCall r y i p).σ B.root).h < a.h)
    (hs : SignAt r x k a)
    (hcmp : ∀ T ∈ HonestBlocks r, T.root = a.T → Goldilocks.Compatible (HonestBlocks r) B T) :
    ∃ q Φ E R, ReportEntry r x k q Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      B ∈ (fgBeforeCall r x k q).tree ∧ R ∈ (fgBeforeCall r x k q).tree ∧
      Goldilocks.Anc (HonestBlocks r) B R ∧
      ((fgBeforeCall r x k q).σ B.root).h < ((fgBeforeCall r x k q).σ R.root).h := by
  obtain ⟨q, Φ, E, hrep, -, -, hh, hT⟩ := signAt_report hs
  obtain ⟨e, he, ℓ, hc, hcall, rfl, hsrc⟩ := hrep
  have hf := report_frame_eq_replay he hc hcall
  have hrep : ReportEntry r x k q ℓ.frame E := ⟨e, he, ℓ, hc, hcall, rfl, hsrc⟩
  obtain ⟨R, hR, hRe, _⟩ := report_in_frame q ℓ.frame E hrep
  let st := fgBeforeCall r x k q
  have hr := reachable_fgBeforeCall (r := r) x k q
  have hRt : R ∈ st.tree := (hf ▸ hR).1
  obtain ⟨⟨T, hTs, hTr, hTR, hTh, hTT⟩, _⟩ := Store.entry_state_of_source _ _ _ _ hr R hRt
  have hEr : E.root = R.root := calc
    E.root = (eraseBlock R).root := congrArg Block.root hRe.symm
    _ = R.root := rfl
  have hTr' : (st.σ E.root).Th = T.root := (congrArg (fun u => (st.σ u).Th) hEr).trans hTr.symm
  have haH : a.h = (st.σ T.root).h := hh.trans (congrArg (fun u => (st.σ u).h) hTr')
  have haT : a.T = T.root :=
    (hT.trans (congrArg (fun u => (st.σ u).Th) hTr')).trans (hTT.trans hTr.symm)
  have hk : k < r.2.events.length := by obtain ⟨_, hk, _, _, _⟩ := hs; exact hk
  have hU : st.tree ⊆ HonestBlocks r := reportStore_honestBlocks hclean.1 hk hx
  have hV : (fgBeforeCall r y i p).tree ⊆ HonestBlocks r := reportStore_honestBlocks hclean.1 hi hy
  have hcoh := FGProjection.RunCuts.held_coherent r hclean.1 hclean.2
    (S := HonestBlocks r) fun _ ⟨z, l, _, _, _, _, _, hz⟩ =>
      FGProjection.RunCuts.mem_heldBlocks.mpr ⟨z, l, hz⟩
  have hr' := reachable_fgBeforeCall (r := r) y i p
  have hne : B ≠ T := by
    intro he
    have hEq := ProtocolBlocks.σ_eq_of_mem hr' hr hcoh.1 hV hU hB (he.symm ▸ hTs)
    exact (lt_irrefl a.h) (by rwa [hEq, he, ← haH] at hhigh)
  rcases hcmp T (hU hTs) haT.symm with hBT | hTB
  · have hb := (Anc.mem (ProtocolBlocks.anc_of_anc_universe hr hcoh hU hBT hTs) hne).1
    have hEq := ProtocolBlocks.σ_eq_of_mem hr' hr hcoh.1 hV hU hB hb
    have hBR : (st.σ B.root).h < (st.σ R.root).h := by rwa [← hTh, ← haH, ← hEq]
    exact ⟨q, ℓ.frame, E, R, hrep, hR, hRe, hb, hRt, hBT.trans (Anc.mono hU hTR), hBR⟩
  · have hTB' := ProtocolBlocks.anc_of_anc_universe hr' hcoh hV hTB hB
    have hTt := (Anc.mem hTB' hne.symm).1
    have hEq := ProtocolBlocks.σ_eq_of_mem hr' hr hcoh.1 hV hU hTt hTs
    have hle := Healing.h_le_of_store_anc hr' hTB'
    rw [hEq, ← haH] at hle
    exact (not_le_of_gt hhigh hle).elim

open Goldilocks FG in
private theorem counted_progress {n : Nat} {σ : ChainState n} {atts : List (FG.Att n)}
    {v : Fin n} (hv : v ∈ (atts.foldl ChainState.processAtt σ).prog) :
    v ∈ σ.prog ∨ ∃ a ∈ atts, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th := by
  induction atts generalizing σ with
  | nil => exact Or.inl hv
  | cons a as ih =>
    obtain ⟨f, p, t, he⟩ := ChainState.foldl_processAtt_eq σ [a]
    simp only [List.foldl_cons, List.foldl_nil] at he
    rcases ih hv with h | ⟨b, hb, hv', hh, hT⟩
    · have h' : v ∈ σ.prog ∨ (a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th) := by
        unfold ChainState.processAtt at h
        dsimp only at h
        repeat' split at h
        all_goals simp_all
        all_goals exact h.elim (fun h => Or.inr h.symm) Or.inl
      exact h'.imp_right fun h => ⟨a, List.mem_cons_self, h⟩
    · rw [he] at hh hT
      exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hv', hh, hT⟩

set_option maxHeartbeats 600000 in
-- Rewriting the counted state under `heightEvents` elaborates the dependent store parameters.
open Goldilocks FG in
/-- The row witnessing a crossing names an entry held in that same store. -/
private theorem crossing_row {P : Goldilocks.Params} {ACP : Type} {genesis : ACP}
    {st : Store P ACP} (hr : st.Reachable genesis) {W : NodeBlock P ACP} (hW : W ∈ st.tree)
    {H : Set (Fin P.n)} (hq : Hᶜ.ncard < P.fg.q) {j : Nat} (hj : 1 ≤ j)
    (hcross : j < (st.σ W.root).h) :
    ∃ C ∈ st.tree, ∃ row ∈ C.fgPayload, row.val ∈ H ∧ row.h = j ∧
      ∃ T ∈ st.tree, T.root = row.T := by
  suffices inv : (∀ v ∈ (st.σ W.root).prog, ∃ C ∈ st.tree, ∃ row ∈ C.fgPayload,
      row.val = v ∧ row.h = (st.σ W.root).h ∧ row.T = (st.σ W.root).Th) ∧
      (j < (st.σ W.root).h → ∃ C ∈ st.tree, ∃ row ∈ C.fgPayload, row.val ∈ H ∧
        row.h = j ∧ ∃ T ∈ st.tree, T.root = row.T) from inv.2 hcross
  clear hcross
  have hg := (Store.accepted_tree _ _ _ _ hr).2.2.2 W hW
  clear hW
  induction hg with
  | refl =>
    change (∀ v ∈ (st.σ P.genesisRoot).prog, _) ∧ (j < (st.σ P.genesisRoot).h → _)
    rw [ProtocolBlocks.σ_genesis hr]
    refine ⟨fun _ h => (Finset.notMem_empty _ h).elim, fun hj' => ?_⟩
    simp [ChainState.init] at hj'
    omega
  | @tail X Y _ hpar ih =>
    obtain ⟨hX, hY, hp⟩ := hpar
    obtain ⟨-, -, -, ht⟩ := ProtocolBlocks.step_σ hr hY hp
    obtain ⟨-, heq⟩ := P.fg.stateTransition_eq_some.1 ht
    obtain ⟨f, prog, target, hf⟩ := ChainState.foldl_processAtt_eq
      { st.σ X.root with s := Y.fgView.slot } Y.fgView.atts
    have hsub := ChainState.foldl_processAtt_target_subset { st.σ X.root with s := Y.fgView.slot }
      Y.fgView.atts (by
        obtain ⟨_, _, _, _, hcs⟩ := Store.chain_state_of_chain _ _ _ _ hr X hX
        obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := chain_invariants _ _ _ hcs
        exact h)
    have hP := fun v => @counted_progress _ { st.σ X.root with s := Y.fgView.slot } Y.fgView.atts v
    rw [hf] at hsub hP
    dsimp only at hsub hP
    let σ : ChainState P.fg.n := st.σ X.root
    let counted := { σ with s := Y.fgView.slot, L := Y.fgView.root,
                            fin := f, prog := prog, target := target }
    have hstep : P.fg.heightEvents counted = st.σ Y.root :=
      (congrArg (fun s : ChainState P.fg.n => P.fg.heightEvents { s with L := Y.fgView.root })
        hf).symm.trans heq
    obtain ⟨_, _, _, rfl, -, hc⟩ := P.fg.heightEvents_cases counted
    rw [← hstep]
    have origin (v : Fin P.n) (hv : v ∈ prog) : ∃ C ∈ st.tree, ∃ row ∈ C.fgPayload,
        row.val = v ∧ row.h = (st.σ X.root).h ∧ row.T = (st.σ X.root).Th :=
      (hP v hv).elim (ih.1 v) (fun ⟨a, ha, h⟩ => ⟨Y, hY, a, ha, h⟩)
    have crossed (Q : Finset (Fin P.n)) (hQ : P.fg.q ≤ Q.card) (hmem : Q ⊆ prog)
        (hj' : j < (st.σ X.root).h + 1) : ∃ C ∈ st.tree, ∃ row ∈ C.fgPayload,
          row.val ∈ H ∧ row.h = j ∧ ∃ T ∈ st.tree, T.root = row.T := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | hj'
      · exact ih.2 hj'
      have hv : ∃ v ∈ Q, v ∈ H := by
        by_contra! h
        have hle := Set.ncard_le_ncard (show (↑Q : Set (Fin P.n)) ⊆ Hᶜ from h) (Set.toFinite _)
        rw [Set.ncard_coe_finset] at hle
        omega
      obtain ⟨v, hv, hvH⟩ := hv
      obtain ⟨C, hC, row, hrow, rfl, hh, hT⟩ := origin v (hmem hv)
      obtain ⟨⟨T, hTs, hTr, _, _, _⟩, _⟩ := Store.entry_state_of_source _ _ _ _ hr X hX
      exact ⟨C, hC, row, hrow, hvH, hh.trans hj'.symm, T, hTs, hTr.trans hT.symm⟩
    rcases hc with ⟨h, he⟩ | ⟨-, h, he⟩ | ⟨-, -, he⟩ <;> rw [he]
    · exact ⟨fun _ h => (Finset.notMem_empty _ h).elim, crossed target h.1 hsub⟩
    · exact ⟨fun _ h => (Finset.notMem_empty _ h).elim, crossed prog h.1 (Finset.Subset.refl _)⟩
    · exact ⟨origin, ih.2⟩

open Goldilocks Model Family CallLog in
private theorem attest_prefix_log {t : Time} {pre post : List Duty}
    (htick : r.2.events[i]? = some (.tick y t)) (hw : r.1.awake y t = true)
    (hsel : r.2.ownKey y ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role .attest))
    (hds : (protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post) :
    let P := protoOf (epbsFamily ep) r.1
    let nd := r.2.stateBefore i y
    let start : EngineNode ep r.1 := ⟨P.clock nd.st t (mempool r.2.inbox y t), nd.seen⟩
    let mid := (runDutiesLog r.2 y start pre).1.1
    ∃ tail, eventLog r y i = (runDutiesLog r.2 y start pre).2 ++
      (actLog mid.st .attest).2 ++ tail := by
  dsimp only
  simp only [eventLog, htick, tickLog, hw, ↓reduceIte]
  unfold runDutiesLog
  rw [hds]
  unfold foldLog
  rw [List.foldl_append, List.foldl_cons]
  have keep (xs : List Duty) :
      ∀ (s : (EngineNode ep r.1 × List (protoOf (epbsFamily ep) r.1).Object) ×
        List (LogEntry (Family.params (Reads.atCut r y i)))), ∃ tail,
      (xs.foldl (fun (z : _ × List (LogEntry (Family.params (Reads.atCut r y i)))) d =>
        let u := dutyStepLog r.2 y z.1.1 d
        ((u.1.1, z.1.2 ++ u.1.2), z.2 ++ u.2)) s).2 = s.2 ++ tail := by
    induction xs with
    | nil => exact fun _ => ⟨[], (List.append_nil _).symm⟩
    | cons d xs ih =>
      intro s
      rw [List.foldl_cons]
      obtain ⟨u, hu⟩ := ih _
      exact ⟨_, hu.trans (List.append_assoc _ _ _)⟩
  obtain ⟨tail, ht⟩ := keep post _
  rw [ht]
  apply Exists.intro
  · simp only [dutyStepLog, hsel, ↓reduceIte, List.append_assoc]
    rfl

open Goldilocks Model Family CallLog FGProjection in
/-- A released row also exposes its report at the state immediately before `.attest`. -/
private theorem release_report {x : V} {k : Nat} {t : Time} {o : Wire.Object (Fintype.card V)}
    {a : FG.Att (Fintype.card V)} (hs : r.2.SendsAt x k t) (ho : o ∈ r.2.releasesAt k)
    (hm : o.msg = .data (.fg a)) :
    SignAt r x k a ∧ r.2.events[k]? = some (.tick x t) ∧ ∃ pre post,
      (protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post ∧
      ∃ (q : Nat) (e : LogEntry (params (Reads.atCut r x k)))
        (ℓ : ACLabel (epbsAC (params (Reads.atCut r x k)))),
        (eventLog r x k)[q]? = some e ∧ e.cut = .ac ℓ ∧ ℓ.call = .toFG ∧
        let nd := r.2.stateBefore k x
        let start : EngineNode ep r.1 := ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t
          (mempool r.2.inbox x t), nd.seen⟩
        fgBeforeCall r x k q = (r.2.runDuties x start pre).1.st.node.fg := by
  obtain ⟨he, _, hw, hsel, pre, post, hds, ha⟩ := RunCuts.released_fg_attest r.2 hs ho hm
  let P := protoOf (epbsFamily ep) r.1
  let nd := r.2.stateBefore k x
  let start : EngineNode ep r.1 := ⟨P.clock nd.st t (mempool r.2.inbox x t), nd.seen⟩
  let mid := (runDutiesLog r.2 x start pre).1.1
  have hmid : mid = (r.2.runDuties x start pre).1 :=
    congrArg Prod.fst (runDutiesLog_state r.2 x start pre)
  obtain ⟨hp, B, Λ, hB, hsign⟩ := Calls.attestsAt_iff.mp (hmid.symm ▸ ha)
  let next := (Node.acToFG mid.st.node mid.st.time).1
  let ℓ : ACLabel (epbsAC (params mid.st)) := ⟨.toFG, mid.st.node.fg.toFrame, []⟩
  let e : LogEntry (params mid.st) := ⟨.duty .attest, .ac ℓ, mid.st.node.ac, next.ac⟩
  let e' : LogEntry (params mid.st) := ⟨.duty .attest, .fg (.attest B (some a)), next.ac, next.ac⟩
  have hentries : (actLog mid.st .attest).2 = [e, e'] := by
    classical
    simp only [actLog, hp, hB, hsign, not_true_eq_false, ↓reduceIte]
    rfl
  obtain ⟨tail, hlog⟩ := attest_prefix_log he hw hsel hds
  let prelog := (runDutiesLog r.2 x start pre).2
  change eventLog r x k = prelog ++ (actLog mid.st .attest).2 ++ tail at hlog
  rw [hentries, List.append_assoc] at hlog
  have hmem' : e' ∈ eventLog r x k := by
    rw [hlog]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hq : (eventLog r x k)[prelog.length]? = some e := by
    rw [hlog, List.getElem?_append_right (by omega)]
    simp
  refine ⟨⟨B, (List.getElem?_eq_some_iff.mp he).1, e', hmem', rfl⟩,
    he, pre, post, hds, prelog.length, e, ℓ, hq, rfl, rfl, ?_⟩
  unfold fgBeforeCall
  rw [hlog, List.take_left]
  have hfg := runDutiesLog_replay r.2 x start pre
  change _ = mid.st.node.fg at hfg
  rw [hmid] at hfg
  refine Eq.trans ?_ hfg
  congr 1
  funext st entry
  cases entry.cut with
  | ac l => rfl
  | fg l =>
    cases l with
    | block B accepted => cases accepted <;> rfl
    | attest B a => rfl
    | attestation a => rfl

open Goldilocks Model Family FGProjection.Calls FGProjection.RunCuts in
private theorem carried_release_before_attest {t : Time} {pre post : List Duty}
    (hv : (epbsSystem ep V).Valid r)
    (hds : (protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post)
    {C : Beacon (Fintype.card V)} {row : FG.Att (Fintype.card V)}
    (hC : let P := protoOf (epbsFamily ep) r.1
      let nd := r.2.stateBefore i y
      let start : Model.Node P := ⟨P.clock nd.st t (mempool r.2.inbox y t), nd.seen⟩
      C ∈ (r.2.runDuties y start pre).1.st.node.fg.tree)
    (hrow : row ∈ C.fgPayload) (hh : r.2.point.HonestAt (r.2.key row.val) r.2.horizon) :
    ∃ k < i, ∃ s o, r.2.SendsAt (r.2.key row.val) k s ∧ o ∈ r.2.releasesAt k ∧
      o.msg = .data (.fg row) := by
  classical
  let P := protoOf (epbsFamily ep) r.1
  let nd := r.2.stateBefore i y
  let start : Model.Node P := ⟨P.clock nd.st t (mempool r.2.inbox y t), nd.seen⟩
  have hn : 0 < (pubOf r.1).n := Nat.zero_lt_of_lt nd.st.key.isLt
  obtain ⟨ds, hcanon, hno⟩ := duties_split (ep := ep) (E := r.1) hn t
  have hp : pre = ds := by
    change List Duty at ds
    have heq : ds ++ .attest :: [.retry] = pre ++ .attest :: post := hcanon.symm.trans hds
    rcases List.append_eq_append_iff.mp heq with ⟨more, hp, hm⟩ | ⟨more, hp, hm⟩
    · cases more with
      | nil => exact hp.trans (List.append_nil _)
      | cons d more =>
        have hbad : Duty.attest ∈ ([.retry] : List Duty) := by
          rw [(List.cons.inj hm).2]
          exact List.mem_append_right _ List.mem_cons_self
        simp at hbad
    · cases more with
      | nil => exact (List.append_nil _).symm.trans hp.symm
      | cons d more =>
        obtain rfl := (List.cons.inj hm).1
        exact ((hno _ (hp.symm ▸ List.mem_append_right _ List.mem_cons_self)).1 rfl).elim
  let ok := fun o : Wire.Object (Fintype.card V) => o.msg = .data (.fg row) → Src r.2 y i o
  have hstart : Held ok start.st := by
    obtain ⟨h1, -, h3, h4⟩ := held_iff.mp ((held_stateBefore r.2 i y).mono
      (ok' := ok) fun _ hx _ => hx)
    exact held_iff.mpr ⟨h1, (fun _ hz => by cases hz), h3, h4⟩
  have hseen : ∀ o ∈ start.seen, AllParts ok o := fun o ho =>
    ((held_seen_stateBefore r.2 i y).2 o ho).mono fun _ hs _ => hs
  have hrelease : ∀ o ∈ (r.2.runDuties y start pre).2, ok o := by
    intro o ho hm
    have hout := ((queues_iff r.2).mp (runQueues r.2 i y)).1
    obtain ⟨-, -, pre', post', hs, -⟩ := runDuties_fg r.2 y pre start
      (outAc_iff.mpr fun c hc => outAc_iff.mp hout c hc) ho hm
    have hmem : Duty.attest ∈ pre := hs ▸ List.mem_append_right _ List.mem_cons_self
    exact ((hno _ (hp ▸ hmem)).1 rfl).elim
  have htree := treeFrom_stateBefore (hn' := hn) r.2 i y
  have htreeStart : TreeFrom hn r.2.hash start.st :=
    htree.of (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx)
  obtain ⟨O, hO, o, ho, ha, hm⟩ :=
    ((htreeStart.runDuties r.2 y pre).prov hC).attestation hrow
  have hparts := (held_iff.mp (held_runDuties r.2 y pre start hstart hseen hrelease).1).1 O hO
  have hsrc : Src r.2 y i o := (hparts.part ho).self hm
  have findRelease {j s O} (hj : j < i)
      (hs : (r.2.SendsAt y j s ∧ O ∈ r.2.releasesAt j) ∨
        r.2.events[j]? = some (.deliver y O s)) (ho' : o ∈ O.parts) :
      ∃ k < i, ∃ s o, r.2.SendsAt (r.2.key row.val) k s ∧ o ∈ r.2.releasesAt k ∧
        o.msg = .data (.fg row) := by
    have htime : evTime r.2 j = s := by
      rcases hs with ⟨hs, -⟩ | he
      · exact sendsAt_time r.2 hs
      · exact evTime_of he
    have hlim : s ≤ r.2.horizon := htime ▸ evTime_le_horizon r.2 hv j
    obtain ⟨k, hk, t', hs', ho'⟩ := signed_part_released r.2 hv hs ho' ha
      (fun hf => hh (r.2.faultyAt_mono hlim hf))
    exact ⟨k, hk.trans_lt hj, t', o, hs', ho', hm⟩
  rw [src_iff] at hsrc
  rcases hsrc with ⟨j, hj, O', s, he, ho'⟩ | ⟨j, hj, s, hs, ho'⟩
  · exact findRelease hj (Or.inr he) ho'
  · exact findRelease hj (Or.inl ⟨hs, ho'⟩) (Model.Obj.Contains.refl o)

open Goldilocks Model in
/-- Every indexed close store, including the end-of-event replay, carries only
previously released honest signatures in its blocks. -/
theorem close_carried_release_before_attest
    (hv : (epbsSystem ep V).Valid r)
    {C : Beacon (Fintype.card V)} {row : FG.Att (Fintype.card V)}
    (hC : C ∈ (fgBeforeCall r y i p).tree) (hrow : row ∈ C.fgPayload)
    (hh : r.2.point.HonestAt (r.2.key row.val) r.2.horizon) :
    ∃ k < i, ∃ t o, r.2.SendsAt (r.2.key row.val) k t ∧ o ∈ r.2.releasesAt k ∧
      o.msg = .data (.fg row) := by
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  exact held_att_released_before hv hn ((fgBeforeCall_tree_bounds y i p).2 hC) hrow hh

open Goldilocks Model Family FGProjection.Calls FGProjection.RunCuts in
/-- Even after the closing tick's retry, an honest row in a seen carrier item
was released earlier: the midpoint tick could not release that item. -/
theorem close_release_before_tick_of_carrier {s : Nat}
    (hv : (epbsSystem ep V).Valid r)
    (he : r.2.events[i]? = some (.tick y (slotStart r (s + 1) + 2 * r.1.ΔAC)))
    {O o : Wire.Object (Fintype.card V)} {it : Wire.Item (Fintype.card V)}
    {k₀ : Fin (Fintype.card V)} {s₀ : Nat} {row : FG.Att (Fintype.card V)}
    (hO : O ∈ (r.2.stateBefore (i + 1) y).st.seen) (hm : O.msg = .item it)
    (ha : O.auth = .signed k₀ (.proposer s₀)) (ho : o ∈ O.parts)
    (hoa : o.auth = .signed row.val .fg) (hom : o.msg = .data (.fg row))
    (hh : r.2.point.HonestAt (r.2.key row.val) r.2.horizon) :
    ∃ k < i, ∃ t o, r.2.SendsAt (r.2.key row.val) k t ∧ o ∈ r.2.releasesAt k ∧
      o.msg = .data (.fg row) := by
  have findRelease {j t O'} (hj : j < i)
      (hc : (r.2.SendsAt y j t ∧ O' ∈ r.2.releasesAt j) ∨
        r.2.events[j]? = some (.deliver y O' t)) (hp : o ∈ O'.parts) :
      ∃ k < i, ∃ t o, r.2.SendsAt (r.2.key row.val) k t ∧ o ∈ r.2.releasesAt k ∧
        o.msg = .data (.fg row) := by
    have ht : evTime r.2 j = t := hc.elim (fun h => sendsAt_time _ h.1) evTime_of
    have hlim := ht ▸ evTime_le_horizon r.2 hv j
    obtain ⟨k, hk, t', hs', ho'⟩ := signed_part_released r.2 hv hc hp hoa
      (fun hf => hh (r.2.faultyAt_mono hlim hf))
    exact ⟨k, hk.trans_lt hj, t', o, hs', ho', hom⟩
  have hsrc := ((held_iff.mp (held_stateBefore r.2 (i + 1) y)).1 O hO).self
  rw [src_iff] at hsrc
  rcases hsrc with ⟨j, hj, O', t, hd, hp⟩ | ⟨j, hj, t, hs, hr⟩
  · have hji : j < i := by
      by_contra! hji
      obtain rfl : j = i := by omega
      rw [he] at hd
      cases hd
    exact findRelease hji (Or.inr hd) (Model.Obj.Contains.trans hp ho)
  · have hji : j < i := by
      by_contra! hji
      have hji' : j = i := by omega
      rw [hji'] at hs hr
      obtain ⟨_, ht, _⟩ := released_proposer_item_tick (r := r) ⟨i, hs, hr⟩ hm ha
      have htime := (sendsAt_time r.2 hs).symm.trans (evTime_of he)
      have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
      have hne : 2 * r.1.ΔAC ≠ 0 := by positivity
      have hmod := congrArg (· % (4 * r.1.ΔAC)) (htime.symm.trans ht)
      change (4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC) % (4 * r.1.ΔAC) =
        (4 * r.1.ΔAC * (s₀ : Int)) % (4 * r.1.ΔAC) at hmod
      rw [Int.add_emod, Int.mul_emod_right, Int.mul_emod_right, zero_add, Int.emod_emod,
        Int.emod_eq_of_lt (by positivity) (by linarith only [hΔ])] at hmod
      exact hne hmod
    exact findRelease hji (Or.inl ⟨hs, hr⟩) ho

open Goldilocks FGProjection.RunCuts in
/-- The high-frame fallback uses the row at successor height, not an arbitrary
signature carried by a higher beacon. It was signed before the close event.
`hline` is the release-indexed anchor-line conclusion for the prefix before the close. -/
theorem close_viable_or_higher_report {g a : Time} (hreset : IsReset r g a)
    (hclean : CleanRun r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    (hcut : resetCut r g ≤ r.2.horizon) (hi : i < r.2.events.length)
    (hy : r.2.point.HonestAt y (evtTime r i))
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ) (ht : ℓ.call = .toFG)
    (hB : B ∈ (fgBeforeCall r y i p).toFrame.tree)
    (hhigh : resetHeight r g < ((fgBeforeCall r y i p).σ B.root).h + 1)
    (hJ : let st := fgBeforeCall r y i p
      st.hmax = st.hj + 1 → (st.σ B.root).h + 1 = st.hmax →
      Goldilocks.Compatible st.tree st.J B)
    (hline : ∀ j < i, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ row : Goldilocks.FG.Att (Fintype.card V),
        o.msg = .data (.fg row) → resetHeight r g < row.h →
        ∀ z l, l ≤ r.2.events.length → let st := (Reads.atCut r z l).node.fg
          ∀ T ∈ st.tree, T.root = row.T →
            ∀ A ∈ st.tree, A.root = B.root → st.Anc T A ∨ st.Anc A T) :
    (let Φ := (fgBeforeCall r y i p).toFrame; B ∈ Φ.viableTree Φ.tree) ∨
    ∃ x k q Φ E R, k < i ∧ r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) ∧
      ReportEntry r x k q Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      B ∈ (fgBeforeCall r x k q).tree ∧ R ∈ (fgBeforeCall r x k q).tree ∧
      Anc (HonestBlocks r) B R ∧
      ((fgBeforeCall r x k q).σ B.root).h < ((fgBeforeCall r x k q).σ R.root).h := by
  rcases close_viable_or_crossed (reachable_fgBeforeCall (r := r) y i p) hB hJ with hv | hW
  · exact Or.inl hv
  obtain ⟨W, hW, hcross⟩ := hW
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) r.2.horizon}
  have hcard : Hᶜ.ncard = r.2.point.faultCount r.2.horizon := by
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
  obtain ⟨C, hC, row, hrow, hx, hh, T, hT, hTr⟩ :=
    crossing_row (reachable_fgBeforeCall (r := r) y i p) hW hq (by omega) hcross
  have hx : r.2.point.HonestAt (r.2.key row.val) r.2.horizon := hx
  have hpost := (fgBeforeCall_tree_bounds (r := r) y i p).2
  obtain ⟨k, hk, hs, hka⟩ := high_carried_row_signed_after_reset hreset hclean.1 hfault hcut hi
    (hpost hC) hrow hx (hh ▸ hhigh)
  obtain ⟨k, hk, hs, hka⟩ : ∃ k < i, SignAt r (r.2.key row.val) k row ∧ a ≤ evtTime r k := by
    rcases Nat.lt_or_eq_of_le hk with hk | hki
    · exact ⟨k, hk, hs, hka⟩
    subst k
    generalize hkey : r.2.key row.val = x at hs
    obtain ⟨t, o, hsend, ho, hm⟩ := signAt_released hs
    obtain ⟨-, htick, pre, post, hds, q, e', ℓ', he', hc', ht', hf'⟩ := release_report hsend ho hm
    have hxy : x = y := by
      -- Only the actor has a nonempty log at this event.
      by_contra hn
      simp [eventLog, htick, Ne.symm hn] at he
    have hkey' := hkey.trans hxy
    clear hkey
    subst x
    have hp := report_index_unique he' hc' ht' he hc ht
    rw [hp] at hf'
    have hCmid := hf' ▸ hC
    obtain ⟨j, hj, s, o', hsend', ho', hm'⟩ :=
      carried_release_before_attest hclean.1 hds hCmid hrow hx
    have hsign := (release_report hsend' ho' hm').1
    have hjtime : evtTime r j ≤ r.2.horizon := by
      have h := List.getElem?_eq_getElem (hj.trans hi)
      have heq : evtTime r j = evTime r.2 j := by
        rw [evTime_of h]
        simp only [evtTime, Model.Run.cutTime, h]
      exact heq.symm ▸ evTime_le_horizon r.2 hclean.1 j
    have hxmax : r.2.point.HonestAt (r.2.key row.val) (max (resetCut r g) (evtTime r j)) :=
      fun hf => hx (r.2.faultyAt_mono (max_le hcut hjtime) hf)
    refine ⟨j, hj, ?_, ?_⟩
    · simpa only [hkey'] using hsign
    by_contra! hja
    exact (not_le_of_gt (hh ▸ hhigh))
      (signed_height_le_before_reset hreset hclean.1 hfault hcut hxmax hsign hja)
  have hktime : evtTime r k ≤ r.2.horizon := by
    have he := List.getElem?_eq_getElem (hk.trans hi)
    have eqTime : evtTime r k = evTime r.2 k := by
      rw [evTime_of he]
      simp only [evtTime, Model.Run.cutTime, he]
    exact eqTime.symm ▸ evTime_le_horizon r.2 hclean.1 k
  have hxmax : r.2.point.HonestAt (r.2.key row.val) (max (resetCut r g) (evtTime r k)) :=
    fun hf => hx (r.2.faultyAt_mono (max_le hcut hktime) hf)
  have hxk : r.2.point.HonestAt (r.2.key row.val) (evtTime r k) :=
    fun hf => hx (r.2.faultyAt_mono hktime hf)
  have hcmp : ∀ U ∈ HonestBlocks r, U.root = row.T →
      Goldilocks.Compatible (HonestBlocks r) B U := by
    obtain ⟨t, o, hsend, ho, hm⟩ := signAt_released hs
    have hpostU := postStore_honestBlocks hclean.1 hi hy
    have htU := hpostU (hpost hT)
    have hcoh := FGProjection.RunCuts.held_coherent r hclean.1 hclean.2
      (S := HonestBlocks r) fun _ ⟨z, l, _, _, _, _, _, hz⟩ =>
        FGProjection.RunCuts.mem_heldBlocks.mpr ⟨z, l, hz⟩
    intro U hU hUr
    have heq : U = T := hcoh.1 hU htU (hUr.trans hTr.symm)
    subst U
    have hc := hline k hk _ t o hsend ho hx row hm (hh ▸ hhigh)
      y (i+1) (by omega) T (hpost hT) hTr B (hpost hB.1) rfl
    exact hc.elim (fun h => Or.inr (Anc.mono hpostU h)) (fun h => Or.inl (Anc.mono hpostU h))
  have hlt : ((fgBeforeCall r y i p).σ B.root).h < row.h := by omega
  obtain ⟨q, Φ, E, R, hrep, hR, hRe, hBt, hRt, hAnc, hHeight⟩ :=
    report_of_higher_sign hclean hxk hy hi hB.1 hlt hs hcmp
  exact Or.inr ⟨_, k, q, Φ, E, R, hk, hxmax, hrep, hR, hRe, hBt, hRt, hAnc, hHeight⟩

open Goldilocks in
/-- A high finalizing witness bypasses delivery: its honest row already came
from a higher report, provided that row's entry is on the anchor's line. -/
theorem earlier_report_of_high_finalized {g : Time} (hh : HealthyRun r g)
    {u : V} {j q : Nat} (hj : j < r.2.events.length)
    (hu : r.2.point.HonestAt u (evtTime r j))
    (hB : B ∈ (fgBeforeCall r u j q).tree)
    (hcut : resetCut r g ≤ r.2.horizon)
    {X : Beacon (Fintype.card V)} (hX : X ∈ (fgBeforeCall r y i p).tree)
    (hF : ((fgBeforeCall r y i p).σ X.root).F = (fgBeforeCall r y i p).F.root)
    (hpos : 1 ≤ ((fgBeforeCall r y i p).σ X.root).hF)
    (hheight : ((fgBeforeCall r u j q).σ B.root).h ≤ ((fgBeforeCall r y i p).σ X.root).hF)
    (hsource : ∀ C ∈ (fgBeforeCall r y i p).tree, ∀ row : FG.Att (Fintype.card V),
      row ∈ C.fgPayload → r.2.point.HonestAt (r.2.key row.val) r.2.horizon →
      ((fgBeforeCall r u j q).σ B.root).h < row.h →
      ∃ k < i, SignAt r (r.2.key row.val) k row ∧
        ∀ T ∈ HonestBlocks r, T.root = row.T → Goldilocks.Compatible (HonestBlocks r) B T) :
    ∃ x k a Φ E R, k < i ∧ r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) ∧
      ReportEntry r x k a Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      B ∈ (fgBeforeCall r x k a).tree ∧ R ∈ (fgBeforeCall r x k a).tree ∧
      Anc (HonestBlocks r) B R ∧
      ((fgBeforeCall r x k a).σ B.root).h < ((fgBeforeCall r x k a).σ R.root).h := by
  obtain ⟨C, hC, row, hrow, hhon, hlt⟩ := close_finality_row_above hh hX hF hpos
  have habove := hheight.trans_lt hlt
  obtain ⟨k, hk, hs, hcmp⟩ := hsource C hC row hrow hhon habove
  obtain ⟨t, o, hsend, ho, hm⟩ := signAt_released hs
  obtain ⟨_, htick, -⟩ := release_report hsend ho hm
  have htime := Family.evtTime_of htick
  have hhorizon := (hh.1.1.in_horizon _ (List.mem_of_getElem? htick)).2
  have hx : r.2.point.HonestAt (r.2.key row.val) (evtTime r k) :=
    fun hf => hhon (r.2.point.faultyAt_mono (htime.trans_le hhorizon) hf)
  have hxmax : r.2.point.HonestAt (r.2.key row.val) (max (resetCut r g) (evtTime r k)) :=
    fun hf => hhon (r.2.point.faultyAt_mono (max_le hcut (htime.trans_le hhorizon)) hf)
  obtain ⟨a, Φ, E, R, hrep, hR, hRe, hBt, hRt, hAnc, hHeight⟩ :=
    report_of_higher_sign hh.1 hx hu hj hB habove hs hcmp
  exact ⟨_, k, a, Φ, E, R, hk, hxmax, hrep, hR, hRe, hBt, hRt, hAnc, hHeight⟩

open Goldilocks in
/-- The indexed finalized floor is below the anchor, or a carried finality row
leads to an earlier higher report. This works at the full replay length too. -/
theorem close_floor_or_earlier_report {g : Time} (hh : HealthyRun r g)
    {u : V} {j q : Nat} (hq : q < (eventLog r u j).length)
    (hu : r.2.point.HonestAt u (evtTime r j))
    (hB : B ∈ (fgBeforeCall r u j q).tree) (hpos : 1 ≤ ((fgBeforeCall r u j q).σ B.root).h)
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    (hcut : resetCut r g ≤ r.2.horizon)
    (hsource : ∀ C ∈ (fgBeforeCall r y i p).tree, ∀ row : FG.Att (Fintype.card V),
      row ∈ C.fgPayload → r.2.point.HonestAt (r.2.key row.val) r.2.horizon →
      ((fgBeforeCall r u j q).σ B.root).h < row.h →
      ∃ k < i, SignAt r (r.2.key row.val) k row ∧
        ∀ T ∈ HonestBlocks r, T.root = row.T → Goldilocks.Compatible (HonestBlocks r) B T) :
    Anc (HonestBlocks r) (fgBeforeCall r y i p).F B ∨
    ∃ x k a Φ E R, k < i ∧ r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) ∧
      ReportEntry r x k a Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      B ∈ (fgBeforeCall r x k a).tree ∧ R ∈ (fgBeforeCall r x k a).tree ∧
      Anc (HonestBlocks r) B R ∧
      ((fgBeforeCall r x k a).σ B.root).h < ((fgBeforeCall r x k a).σ R.root).h := by
  obtain ⟨-, -, -, -, -, -, X, hX, hF⟩ :=
    Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y i p)
  by_cases hlt : ((fgBeforeCall r y i p).σ X.root).hF < ((fgBeforeCall r u j q).σ B.root).h
  · exact Or.inl (close_floor_anc_of_low_finalized hh hq hu hB hi hy hX hF hlt)
  · have hle := Nat.le_of_not_gt hlt
    exact Or.inr (earlier_report_of_high_finalized hh (isCall_of_log_index hq).1 hu hB hcut hX hF
      (hpos.trans hle) hle hsource)

open Goldilocks FGProjection.RunCuts in
/-- Compare a high signed target to an anchor in a different store. The proof
does not need the anchor and target to be held together before service. -/
theorem close_signed_target_comparable (hclean : CleanRun r) {Q : Lock → Nat → Prop} {H : Nat}
    (hA : AttSourcedByLock r Q H) (hB : B ∈ HonestBlocks r)
    {k : Nat} {w : V} {t : Time} {o : Wire.Object (Fintype.card V)}
    {row : FG.Att (Fintype.card V)} (hs : r.2.SendsAt w k t) (ho : o ∈ r.2.releasesAt k)
    (hw : r.2.point.HonestAt w r.2.horizon) (hm : o.msg = .data (.fg row)) (hH : H < row.h)
    (hlines : ∀ l, Q l (k + 1) → RootsComparable r l.target.root B.root) :
    ∀ T ∈ HonestBlocks r, T.root = row.T → Goldilocks.Compatible (HonestBlocks r) B T := by
  intro T hT hTr
  obtain ⟨l, hl, X, hX, hXr, L, hL, hLr, hXL⟩ :=
    attSourcedByLock_iff.mp hA k w t o hs ho hw row hm hH
  have hcoh := heldBlocks_coherent hclean.1 hclean.2
  have hTh := honestBlocks_subset_held hT
  have hBh := honestBlocks_subset_held hB
  obtain rfl : X = T := hcoh.1 hX hTh (hXr.trans hTr.symm)
  have hcmp := comparable_of_anc_comparable hcoh.1 hXL
    (rootsComparable_iff.mp (hlines l hl) L hL hLr B hBh rfl)
  obtain ⟨v, j, s, hj, hs₀, hsj, hv, hBv⟩ := hB
  obtain ⟨v', j', s', hj', hs₀', hsj', hv', hTv⟩ := hT
  rcases hcmp with h | h
  · exact Or.inr ((store_anc_of_held_anc hcoh h hBv).mono
      (fun _ hC => ⟨v, j, s, hj, hs₀, hsj, hv, hC⟩))
  · exact Or.inl ((store_anc_of_held_anc hcoh h hTv).mono
      (fun _ hC => ⟨v', j', s', hj', hs₀', hsj', hv', hC⟩))

open Goldilocks Model in
/-- Split the close floor from the comparison of the source locks of its
carried rows. Strict release chronology holds even in the full replay. -/
theorem close_floor_or_report_of_lock_sources {g : Time} (hh : HealthyRun r g)
    {Q : Lock → Nat → Prop} (hA : AttSourcedByLock r Q (resetHeight r g))
    {u : V} {j q : Nat} (hq : q < (eventLog r u j).length)
    (hu : r.2.point.HonestAt u (evtTime r j)) (hB : B ∈ (fgBeforeCall r u j q).tree)
    (hhigh : resetHeight r g < ((fgBeforeCall r u j q).σ B.root).h)
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    (hcut : resetCut r g ≤ r.2.horizon)
    (hlines : ∀ k < i, ∀ l, Q l (k + 1) → RootsComparable r l.target.root B.root) :
    Anc (HonestBlocks r) (fgBeforeCall r y i p).F B ∨
    ∃ x k a Φ E R, k < i ∧ r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) ∧
      ReportEntry r x k a Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      B ∈ (fgBeforeCall r x k a).tree ∧ R ∈ (fgBeforeCall r x k a).tree ∧
      Anc (HonestBlocks r) B R ∧
      ((fgBeforeCall r x k a).σ B.root).h < ((fgBeforeCall r x k a).σ R.root).h := by
  refine close_floor_or_earlier_report hh hq hu hB (by omega) hi hy hcut ?_
  intro C hC row hrow hhon hheight
  obtain ⟨k, hk, t, o, hs, ho, hm⟩ := close_carried_release_before_attest hh.1.1 hC hrow hhon
  exact ⟨k, hk, (release_report hs ho hm).1,
    close_signed_target_comparable hh.1 hA (reportStore_honestBlocks hh.1.1
      (isCall_of_log_index hq).1 hu hB) hs ho hhon hm (hhigh.trans hheight) (hlines k hk)⟩

open Goldilocks in
/-- The drained source-lock comparison supplies the floor split at any index of
the close event: use zero for service, the report index for viability, and the
length of the log for the post-event floor. -/
theorem close_floor_or_report_of_drained {g a z : Time} (hh : HealthyRun r g)
    (hD : DrainedAt ep r g a B.slot z) (hBh : B ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    (hvoted : LineVotedBy r B z) (hkept : LineKeptByHonest r B (evtTime r i))
    {u : V} {j q : Nat} (hq : q < (eventLog r u j).length)
    (hu : r.2.point.HonestAt u (evtTime r j)) (hB : B ∈ (fgBeforeCall r u j q).tree)
    (hhigh : resetHeight r g < ((fgBeforeCall r u j q).σ B.root).h)
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    (hz : evtTime r i ≤ z) :
    Anc (HonestBlocks r) (fgBeforeCall r y i p).F B ∨
    ∃ x k a Φ E R, k < i ∧ r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) ∧
      ReportEntry r x k a Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      B ∈ (fgBeforeCall r x k a).tree ∧ R ∈ (fgBeforeCall r x k a).tree ∧
      Anc (HonestBlocks r) B R ∧
      ((fgBeforeCall r x k a).σ B.root).h < ((fgBeforeCall r x k a).σ R.root).h := by
  have hr := resetCut_le_horizon hD
  have hA := attSourcedByLock_high hh.1.1 hh.1.2 hr (highSourceFloor_of hh.1.1 hh.1.2 hD hF)
  apply close_floor_or_report_of_lock_sources hh hA hq hu hB hhigh hi hy hr
  intro k hk l hl
  have hkl : k + 1 ≤ r.2.events.length := by omega
  have hkz := (cutTime_le hh.1.1 (show k + 1 ≤ i + 1 by omega) (by omega)).trans hz
  refine rootsComparable_high hh.1.1 hh.1.2 hD hBh hF hK hvoted hl hkl hkz ?_
  intro c jc hc hcH hjc hcs
  exact (lineKeptByHonest_iff.mp hkept) c jc hc hcH
    (cutTime_le hh.1.1 (by omega : jc + 1 ≤ i + 1) hi) hcs

open Goldilocks in
/-- At the specified close cut, use the regular fast lock if the anchor is
viable. If the frame has crossed its next height, retain the earlier report. -/
theorem final_anchor_report_at_close {g a : Time} (hh : HealthyRun r g) (hreset : IsReset r g a)
    (hcut : resetCut r g ≤ r.2.horizon) (hg : max g 0 ≤ slotStart r B.slot)
    (htick : r.2.events[i]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)))
    (hy : r.2.point.HonestAt y (evtTime r i))
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ) (ht : ℓ.call = .toFG)
    (hB : B ∈ (fgBeforeCall r y i p).toFrame.tree)
    (hseed : resetHeight r g + 1 ≤ ((fgBeforeCall r y i p).σ B.root).h)
    (hline : HonestTargetsOnLineBefore r (resetHeight r g) B i)
    (hlock : B ∈ (fgBeforeCall r y i p).toFrame.viableTree (fgBeforeCall r y i p).toFrame.tree →
      ∃ e₀ expiry, (eventLog r y i)[0]? = some e₀ ∧
        (⟨⟨B.root, .pending⟩, B.slot, true, expiry⟩ : Lock) ∈ e₀.acPost.locks ∧
        B.slot + 1 ≤ expiry) :
    (let sp := Family.params (Reads.atCut r y i)
     let Φ := eraseFrame ℓ.frame
     let A := eraseState e.acPre
     let t := evtTime r i
     let b : Node := ⟨B.root, .pending⟩
     AC.domain sp A Φ Φ.tree b ∧
       (∃ l ∈ AC.live sp A Φ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Φ b l.target) ∧
       ∃ E R, ReportEntry r y i p ℓ.frame E ∧ R ∈ ℓ.frame.tree ∧ eraseBlock R = E ∧
         Anc (HonestBlocks r) B R) ∨
    ∃ x k q Φ E R, k < i ∧ r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) ∧
      ReportEntry r x k q Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      B ∈ (fgBeforeCall r x k q).tree ∧ R ∈ (fgBeforeCall r x k q).tree ∧
      Anc (HonestBlocks r) B R ∧
      ((fgBeforeCall r x k q).σ B.root).h < ((fgBeforeCall r x k q).σ R.root).h := by
  have hi := (List.getElem?_eq_some_iff.mp htick).1
  have htime : evtTime r i = slotStart r (B.slot + 1) + 2 * r.1.ΔAC :=
    Family.evtTime_of htick
  have hz := (hh.1.1.in_horizon _ (List.mem_of_getElem? htick)).2
  have hJ := close_tight_justification_of_high_line hh hi hy hB.1 hseed
    (fun _ hC _ hrow hh' => close_carried_release_before_attest hh.1.1 hC hrow hh') hline
  have hhigh : resetHeight r g < ((fgBeforeCall r y i p).σ B.root).h + 1 := by omega
  rcases close_viable_or_higher_report hreset hh.1 hh.2.2.2.1.1 hcut hi hy he hc ht hB hhigh hJ
      (honestTargetsOnLineBefore_iff.mp hline) with hv | hprev
  · obtain ⟨e₀, h₀, hlocks, hf, hj, hchain⟩ :=
      CallLog.regular_close_at_attest_index hh hg hz (htime ▸ hy) htick he hc ht
    obtain ⟨e₀', expiry, h₀', hl, hexp⟩ := hlock hv
    obtain rfl : e₀' = e₀ := Option.some.inj (h₀'.symm.trans h₀)
    have hs := (CallLog.eventLog_healthy_regular_close hh hg htick).1
    have hs' : (Family.params (Reads.atCut r y i)).slot (evtTime r i) = B.slot + 1 := by
      rw [htime]
      exact hs
    exact Or.inl (report_entry_of_viable_stored he hc ht hf hh.1.1 hy (hf ▸ hv)
      (hlocks.symm ▸ hl) (hs'.symm ▸ hexp) (hs'.symm ▸ Nat.le_succ (B.slot + 1)) hj hchain)
  · exact Or.inr hprev

/-- The final-cover contract phrases unanimity over actual logged emissions.
Every honest tally cast used by the regular close has such an emission in its
first delay, so it is covered by the same unanimity premise before the close. -/
theorem final_anchor_casts_of_logged_casts (hv : (epbsSystem ep V).Valid r) {z : Time}
    (hz : slotStart r B.slot + r.1.ΔAC ≤ z)
    (hcasts : ∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
      e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
      v.slot = B.slot → evtTime r k ≤ z → v.target = ⟨B.root, .pending⟩)
    {v k} (hemit : EmittedAt r v k) (hs : v.slot = B.slot) :
    v.target = ⟨B.root, .pending⟩ := by
  obtain ⟨q, hq, hvote, hhonest⟩ := emittedAt_iff.mp hemit
  obtain ⟨ev, hev, htime⟩ := cast_event r hv hq hvote
  obtain ⟨e, he, ℓ, hc, em, hem, hm⟩ := (Family.mem_talliesAt hv hq hvote).1
  have hon : r.2.point.HonestAt (r.2.key v.signer) (evtTime r k) := by
    rwa [Family.evtTime_of hev, htime]
  exact hcasts _ k e ℓ em v hon he hc hem hm hs
    ((emittedAt_time hv hemit).2.trans (by simpa only [slotStart, hs] using hz))

/-- A drained slot with unanimous logged HEADs has an actual honest cast for the
fixed anchor by its deadline. The cast witnesses the voted line; no batch
assumption is needed. -/
theorem final_anchor_seed_cast {g a z : Time} (hh : HealthyRun r g)
    (hD : DrainedAt ep r g a B.slot z) (hB : B ∈ HonestBlocks r)
    (hs : 0 < B.slot) (hg : g ≤ slotStart r (B.slot - 1))
    (hg₀ : max g 0 ≤ slotStart r B.slot) (hz : slotStart r B.slot + 3 * r.1.ΔAC ≤ z)
    (hcasts : ∀ c k, EmittedAt r c k → c.slot = B.slot → c.target = ⟨B.root, .pending⟩) :
    ∃ c k, EmittedAt r c k ∧ c.slot = B.slot ∧ c.target = ⟨B.root, .pending⟩ ∧
      evtTime r k ≤ slotStart r B.slot + r.1.ΔAC ∧ LineVotedBy r B z := by
  classical
  have hv := hh.1.1
  have hzH := hD.2.2.2.2.2
  have hΔ := r.1.ΔAC_pos
  have hd : slotStart r B.slot + r.1.ΔAC ≤ z := by linarith only [hz, hΔ]
  have hcard : (r.2.sel (.c1 B.slot)).card = min ep.headSeats (Fintype.card V) :=
    (show r.2.ExecutionValid from hv).selValid (.c1 B.slot)
  let _ : Nonempty V := ⟨r.2.key B.proposer⟩
  have hne : (r.2.sel (.c1 B.slot)).Nonempty :=
    Finset.card_pos.mp (hcard ▸ lt_min ep.headSeats_pos Fintype.card_pos)
  have hM := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hD.2.2.1 (s := B.slot)
    (show max g 0 ≤ slotStart r B.slot + r.1.ΔAC by linarith only [hg₀, hΔ])
    (hd.trans hzH)) hne
  have hk : ∃ k ∈ r.2.sel (.c1 B.slot), r.2.point.HonestAt (r.2.key k) r.2.horizon := by
    by_contra! h
    have hf : (r.2.sel (.c1 B.slot)).filter
        (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon) = r.2.sel (.c1 B.slot) :=
      Finset.filter_eq_self.mpr h
    rw [hf] at hM
    omega
  obtain ⟨k, hk, hkh⟩ := hk
  obtain ⟨c, j, hc, -, hcs⟩ := honest_seat_casts hv hzH hD.2.2.1.2.1.2 B.slot hs hg hz k hk hkh
  have hct := hcasts c j hc hcs
  have htime : evtTime r j ≤ slotStart r B.slot + r.1.ΔAC := by
    change r.2.cutTime (j + 1) ≤ _
    simpa only [slotStart, hcs] using (emittedAt_time hv hc).2
  exact ⟨c, j, hc, hcs, hct, htime, lineVotedBy_iff.mpr
    ⟨c, j, hc, htime.trans hd, hcs.ge,
      ballotAbove_iff.mpr ⟨B, hB, rfl, B, hB, (congrArg Node.root hct).symm, .refl⟩⟩⟩

/-- Read the anchor's drained height at its own indexed acceptance, not at a
later cast or relay. The HEAD witnesses the height; the proposal supplies service. -/
theorem final_anchor_seed_at_proposal {g a z : Time} (hh : HealthyRun r g)
    (hD : DrainedAt ep r g a B.slot z) (hB : B ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    (hP : HonestProposal r i B) {c : HeadVote (Fintype.card V)} {k : Nat}
    (hc : EmittedAt r c k) (hcs : c.slot = B.slot) (hct : c.target.root = B.root)
    (hkt : evtTime r k ≤ z) :
    let v := r.2.key B.proposer
    AcceptAt r v i B ∧ ∃ q, q < (eventLog r v i).length ∧ B ∈ (fgBeforeCall r v i q).tree ∧
      resetHeight r g + 1 ≤ ((fgBeforeCall r v i q).σ B.root).h := by
  intro v
  obtain ⟨q, e, -, he, hec, hq, -⟩ := own_proposal_height_index_of_healthy hh hP
  have hi := (List.getElem?_eq_some_iff.mp hP.1.1).1
  obtain ⟨-, -, -, -, -, -, hblocks, -, -⟩ :=
    Goldilocks.Store.onBlock_fields (fgBeforeCall_of_accepted_block he hec)
  have hb : B ∈ (fgBeforeCall r v i (q + 1)).tree := by
    change (fgBeforeCall r v i (q + 1)).blocks B.root = some B
    rw [hblocks, Function.update_self]
    rfl
  obtain ⟨hsub, hσ⟩ := fgBeforeCall_sub_atCut (r := r) (y := v) (q := q + 1) (Nat.lt_succ_self i)
  have hhigh := hHigh_of_drained hh.1.1 hh.1.2 hD hF hK hc hkt hcs.ge hB hct (hsub hb)
  refine ⟨⟨hi, e, List.mem_of_getElem? he, hec⟩, q + 1, hq, hb, ?_⟩
  rwa [hσ B hb] at hhigh

open Goldilocks in
/-- A run-wide refined path to a rooted target restricts to the actual close
frame. In particular, restriction preserves the status on each parent edge. -/
theorem close_extends_of_runExtends (hclean : CleanRun r)
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    {a b : Node} (h : RunExtends r a b)
    (ha : ∃ S ∈ (Reads.atCut r y i).node.fg.toFrame.tree, S.root = a.root)
    (hb : ∃ T ∈ (Reads.atCut r y i).node.fg.toFrame.tree, T.root = b.root) :
    Extends (eraseFrame (Reads.atCut r y i).node.fg.toFrame) a b := by
  let st := (Reads.atCut r y i).node.fg
  have hr := reachable_atCut (r := r) y i
  have hsub : st.tree ⊆ HonestBlocks r :=
    (fgBeforeCall_tree_bounds y i 0).1.trans (reportStore_honestBlocks hclean.1 hi hy)
  have hcoh := FGProjection.RunCuts.held_coherent r hclean.1 hclean.2
    (S := HonestBlocks r) honestBlocks_subset_held
  have hinj := hcoh.1
  obtain ⟨S, hS, hSr⟩ := ha
  obtain ⟨_, _, h⟩ := h
  induction h with
  | refl => exact .refl
  | @tail x z path edge ih =>
    obtain ⟨T, hT, hTr⟩ := hb
    obtain ⟨P, hP, hPr, hs | ⟨hz, C, hC, hCr, hPC⟩⟩ := edge
    · have hTx : T.root = x.root := hTr.trans (hs.2.1.trans hPr)
      exact (ih ⟨T, hT, hTx⟩).tail
        ⟨eraseBlock T, ⟨T, hT, rfl⟩, hTx, Or.inl ⟨hs.1, hTr.symm, hs.2.2⟩⟩
    · obtain rfl : C = T := hinj hC (hsub hT.1) (hCr.trans hTr.symm)
      obtain ⟨Q, hQ, hQr⟩ := Store.parent_held hr hT.1 hPC.1
      obtain rfl : Q = P := hinj (hsub hQ) hP hQr
      have hPF : st.Anc st.F Q := by
        rcases hT.2.cases_tail with he | ⟨U, hFU, hUT⟩
        · have hnode : a = ⟨S.root, a.status⟩ := by
            cases a
            simp only [Node.mk.injEq, and_true]
            exact hSr.symm
          rw [hnode] at path
          obtain ⟨X, hX, hXr, hSX⟩ := anc_of_extends hinj (hsub hS.1) path
          obtain rfl : X = Q := hinj hX (hsub hQ) (hXr.trans hPr.symm)
          have h₁ := (Anc.slot_le hcoh (Anc.mono hsub hS.2)).1
          have h₂ := (Anc.slot_le hcoh hSX).1
          have h₃ := hPC.2.1
          change st.F.slot ≤ S.slot at h₁
          change C = st.F at he
          rw [← he] at h₁
          omega
        · obtain rfl : U = Q := hinj (hsub hUT.1) (hsub hQ)
            (Option.some.inj (hUT.2.2.symm.trans hPC.1))
          exact hFU
      have hQf : Q ∈ st.toFrame.tree := ⟨hQ, hPF⟩
      exact (ih ⟨Q, hQf, hPr⟩).tail ⟨eraseBlock Q, ⟨Q, hQf, rfl⟩, hPr,
        Or.inr ⟨hz, eraseBlock C, ⟨C, hT, rfl⟩, hTr, hPC⟩⟩

open Goldilocks in
/-- Run-wide comparisons of stored lock targets suffice for the close lock.
Only locks that have not expired and are still rooted need a comparison. -/
theorem close_stored_locks_of_nodesComparable (hclean : CleanRun r)
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    (hB : B ∈ (Reads.atCut r y i).node.fg.toFrame.tree)
    (hcmp : let L := Reads.atCut r y i
      ∀ l ∈ L.node.ac.locks, (Family.params L).slot (evtTime r i) ≤ l.expiry →
        (∃ X ∈ (eraseFrame L.node.fg.toFrame).tree, X.root = l.target.root) →
        NodesComparable r ⟨B.root, .pending⟩ l.target) :
    let L := Reads.atCut r y i
    let Φ := eraseFrame L.node.fg.toFrame
    let b : Node := ⟨B.root, .pending⟩
    ∀ l ∈ L.node.ac.locks, (Family.params L).slot (evtTime r i) ≤ l.expiry →
      (∃ X ∈ Φ.tree, X.root = l.target.root) →
      Extends Φ b l.target ∨ Extends Φ l.target b := by
  intro L Φ b l hl hex hroot
  obtain ⟨_, ⟨X, hX, rfl⟩, hXr⟩ := hroot
  rcases nodesComparable_iff.mp (hcmp l hl hex ⟨_, ⟨X, hX, rfl⟩, hXr⟩) with h | h
  · exact Or.inl (close_extends_of_runExtends hclean hi hy h ⟨B, hB, rfl⟩ ⟨X, hX, hXr⟩)
  · exact Or.inr (close_extends_of_runExtends hclean hi hy h ⟨X, hX, hXr⟩ ⟨B, hB, rfl⟩)

open Goldilocks in
/-- Install the fixed anchor's regular lock in the actual close frame.
Only rooted, unexpired stored targets require a comparison; clipping and the
choice of live anchor are handled by the AC lock lemmas. -/
theorem final_anchor_regular_lock_of_emitted {g z : Time}
    (hh : HealthyRun r g) (hn : NetService r g z)
    (hz : z ≤ r.2.horizon) (hs : 0 < B.slot) (hg : g ≤ slotStart r (B.slot - 1))
    (hg₀ : max g 0 ≤ slotStart r B.slot) (hf : slotStart r B.slot + 3 * r.1.ΔAC ≤ z)
    (htick : r.2.events[i]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)))
    (hy : r.2.point.HonestAt y (evtTime r i)) (hgen : B.root ≠ ep.genesisRoot)
    (hB : B ∈ (Reads.atCut r y i).node.fg.toFrame.tree)
    (hpostFloor : Anc (HonestBlocks r) (Reads.atCut r y (i + 1)).node.fg.F B)
    (hcasts : ∀ a k, EmittedAt r a k → a.slot = B.slot → a.target = ⟨B.root, .pending⟩)
    (hlocks : let L := Reads.atCut r y i
      let sp := Family.params L
      let Φ := eraseFrame L.node.fg.toFrame
      let b : Node := ⟨B.root, .pending⟩
      ∀ l ∈ L.node.ac.locks, sp.slot (evtTime r i) ≤ l.expiry →
        (∃ X ∈ Φ.tree, X.root = l.target.root) →
        Extends Φ b l.target ∨ Extends Φ l.target b) :
    ∃ e expiry, (eventLog r y i)[0]? = some e ∧
      (⟨⟨B.root, .pending⟩, B.slot, true, expiry⟩ : Lock) ∈ e.acPost.locks ∧
      B.slot + 1 ≤ expiry := by
  have hi := (List.getElem?_eq_some_iff.mp htick).1
  have hBhon := postStore_honestBlocks hh.1.1 hi hy ((fgBeforeCall_tree_bounds y i 0).2 hB.1)
  have hcoh := FGProjection.RunCuts.held_coherent r hh.1.1 hh.1.2 (S := HonestBlocks r)
    fun _ ⟨v, l, _, _, _, _, _, hv⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨v, l, hv⟩
  obtain ⟨hfin, hinj, _, hrooted, _⟩ := Family.frame_wellFormed_atCut r y i
  have htime := Family.evtTime_of htick
  let t := slotStart r (B.slot + 1) + 2 * r.1.ΔAC
  let Φ := eraseFrame (Reads.atCut r y i).node.fg.toFrame
  let b : Node := ⟨B.root, .pending⟩
  have hmem : eraseBlock B ∈ Φ.tree := ⟨B, hB, rfl⟩
  have hroot : Extends Φ ⟨Φ.F.root, .pending⟩ b := hrooted b ⟨_, hmem, rfl⟩
  have hc : Confirmation.Candidate Φ B.slot b :=
    ⟨eraseBlock B, hmem, anc_erase (Anc.restrict .refl hB.2), rfl, Or.inl rfl⟩
  have hcmp : let L := Reads.atCut r y i
    let sp := Family.params L
    let A := eraseState L.node.ac
    Extends Φ b (AC.anchor sp A Φ t) ∨ Extends Φ (AC.anchor sp A Φ t) b := by
    dsimp only
    apply AC.anchor_comparable hroot
    intro l hl
    apply AC.live_comparable hinj _ hl
    intro l₀ hm hexp hr
    exact hlocks l₀ hm (htime.symm ▸ hexp) hr
  obtain ⟨e, expiry, he, hl, hle, _⟩ := CallLog.healthy_close_fast_lock (b := b) hh hn hz hs hg
    hg₀ hf htick hy (fun a k ha has _ => hcasts a k ha has)
    (fun X hX hr => by
      obtain rfl : X = B := hcoh.1 hX hBhon hr
      exact ⟨hpostFloor, le_rfl, fun _ => rfl⟩) hfin hinj hc hgen hcmp
  have hslot := (CallLog.eventLog_healthy_regular_close hh hg₀ htick).1
  exact ⟨e, expiry, he, hl, hslot ▸ hle⟩

open Goldilocks in
/-- The regular fast lock from the logged-cast premise of the final report cover. -/
theorem final_anchor_regular_lock {g z : Time} (hh : HealthyRun r g) (hn : NetService r g z)
    (hz : z ≤ r.2.horizon) (hs : 0 < B.slot) (hg : g ≤ slotStart r (B.slot - 1))
    (hg₀ : max g 0 ≤ slotStart r B.slot) (hf : slotStart r B.slot + 3 * r.1.ΔAC ≤ z)
    (htick : r.2.events[i]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)))
    (hy : r.2.point.HonestAt y (evtTime r i)) (hgen : B.root ≠ ep.genesisRoot)
    (hB : B ∈ (Reads.atCut r y i).node.fg.toFrame.tree)
    (hpostFloor : Anc (HonestBlocks r) (Reads.atCut r y (i + 1)).node.fg.F B)
    (hcasts : ∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
      e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
      v.slot = B.slot → evtTime r k ≤ z → v.target = ⟨B.root, .pending⟩)
    (hlocks : let L := Reads.atCut r y i
      let sp := Family.params L
      let Φ := eraseFrame L.node.fg.toFrame
      let b : Node := ⟨B.root, .pending⟩
      ∀ l ∈ L.node.ac.locks, sp.slot (evtTime r i) ≤ l.expiry →
        (∃ X ∈ Φ.tree, X.root = l.target.root) →
        Extends Φ b l.target ∨ Extends Φ l.target b) :
    ∃ e expiry, (eventLog r y i)[0]? = some e ∧
      (⟨⟨B.root, .pending⟩, B.slot, true, expiry⟩ : Lock) ∈ e.acPost.locks ∧
      B.slot + 1 ≤ expiry := by
  have hclosed : slotStart r B.slot + r.1.ΔAC ≤ z := by linarith [r.1.ΔAC_pos]
  exact final_anchor_regular_lock_of_emitted hh hn hz hs hg hg₀ hf htick hy hgen hB hpostFloor
    (fun _ _ ha has => final_anchor_casts_of_logged_casts hh.1.1 hclosed hcasts ha has) hlocks

open Goldilocks in
/-- At any of the three close cuts, a crossed floor supplies an earlier report.
Otherwise serve the anchor, install its regular lock, and read the actual report. -/
theorem final_anchor_report_of_drained {g a z : Time} (hh : HealthyRun r g)
    (hD : DrainedAt ep r g a B.slot z) (hBh : B ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    (hvoted : LineVotedBy r B z) (hkept : LineKeptByHonest r B (evtTime r i))
    (hs : 0 < B.slot) (hg : g ≤ slotStart r (B.slot - 1)) (hg₀ : max g 0 ≤ slotStart r B.slot)
    (hf : slotStart r B.slot + 3 * r.1.ΔAC ≤ z) (hgen : B.root ≠ ep.genesisRoot)
    {u : V} {j q : Nat} (hq : q < (eventLog r u j).length)
    (hu : r.2.point.HonestAt u (evtTime r j)) (hB : B ∈ (fgBeforeCall r u j q).tree)
    (hseed : resetHeight r g + 1 ≤ ((fgBeforeCall r u j q).σ B.root).h)
    (ha : AcceptAt r u j B ∨ OwnBlockAt r u j B)
    (htick : r.2.events[i]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)))
    (hy : r.2.point.HonestAt y (evtTime r i)) (hiz : evtTime r i ≤ z)
    (hd : max (evtTime r j) (max g 0) + r.1.ΔAC ≤ evtTime r i)
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ) (ht : ℓ.call = .toFG)
    (hcasts : ∀ v k, EmittedAt r v k → v.slot = B.slot → v.target = ⟨B.root, .pending⟩)
    (hlocks : Anc (HonestBlocks r) (Reads.atCut r y (i + 1)).node.fg.F B →
      let L := Reads.atCut r y i
      ∀ l ∈ L.node.ac.locks, (Family.params L).slot (evtTime r i) ≤ l.expiry →
        (∃ X ∈ (eraseFrame L.node.fg.toFrame).tree, X.root = l.target.root) →
        NodesComparable r ⟨B.root, .pending⟩ l.target) :
    (let sp := Family.params (Reads.atCut r y i)
     let Φ := eraseFrame ℓ.frame
     let A := eraseState e.acPre
     let t := evtTime r i
     let b : Node := ⟨B.root, .pending⟩
     AC.domain sp A Φ Φ.tree b ∧
       (∃ l ∈ AC.live sp A Φ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Φ b l.target) ∧
       ∃ E R, ReportEntry r y i p ℓ.frame E ∧ R ∈ ℓ.frame.tree ∧ eraseBlock R = E ∧
         Anc (HonestBlocks r) B R) ∨
    ∃ x k q Φ E R, k < i ∧ r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) ∧
      ReportEntry r x k q Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      B ∈ (fgBeforeCall r x k q).tree ∧ R ∈ (fgBeforeCall r x k q).tree ∧
      Anc (HonestBlocks r) B R ∧
      ((fgBeforeCall r x k q).σ B.root).h < ((fgBeforeCall r x k q).σ R.root).h := by
  have hp := (List.getElem?_eq_some_iff.mp he).1
  have hi := (List.getElem?_eq_some_iff.mp htick).1
  have hn := hD.2.2.2.1.1
  have hz := hD.2.2.2.2.2
  have hreset := hD.2.2.2.1.2.1
  have hcut := resetCut_le_horizon hD
  have hlSource := attSourcedByLock_high hh.1.1 hh.1.2 hcut (highSourceFloor_of hh.1.1 hh.1.2 hD hF)
  have hline : HonestTargetsOnLineBefore r (resetHeight r g) B i := by
    refine honestTargetsOnLineBefore_of_lines (heldBlocks_coherent hh.1.1 hh.1.2) hlSource
      fun l n hn hl => ?_
    have hnT := cutTime_le hh.1.1 (show n ≤ i + 1 by omega) hi
    refine rootsComparable_high hh.1.1 hh.1.2 hD hBh hF hK hvoted hl (hn.trans hi.le)
      (hnT.trans hiz) fun c jc hc hcH hjc hcs => ?_
    exact (lineKeptByHonest_iff.mp hkept) c jc hc hcH
      (cutTime_le hh.1.1 (by omega : jc + 1 ≤ i + 1) hi) hcs
  have floors (q' : Nat) :=
    close_floor_or_report_of_drained (p := q') hh hD hBh hF hK hvoted hkept hq hu hB
      (by omega) hi hy hiz
  rcases (floors 0).symm with hreport | hstart
  · exact Or.inr hreport
  rcases (floors p).symm with hreport | hframe
  · exact Or.inr hreport
  rcases (floors (eventLog r y i).length).symm with hreport | hpost
  · exact Or.inr hreport
  rw [CallReplayFull] at hpost
  have hstart' : Anc (HonestBlocks r) (Reads.atCut r y i).node.fg.F B := by
    simpa [fgBeforeCall] using hstart
  obtain ⟨hB₀, hBp, hheight⟩ :=
    rooted_high_at_close_of_service hh hq hu hB hseed ha hp hy hn hiz hd hstart' hframe
  have hl := final_anchor_regular_lock_of_emitted hh hn hz hs hg hg₀ hf htick hy hgen hB₀ hpost
    hcasts (close_stored_locks_of_nodesComparable hh.1 hi hy hB₀ (hlocks hpost))
  exact final_anchor_report_at_close hh hreset hcut hg₀ htick hy he hc ht hBp hheight hline
    (fun _ => hl)

end Consensus.EpbsGoldilocks

end
