module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Rise
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # One round of the reset rise

Under a constant frame, a warm honest proposal is below every reader's justified cache
(stock `HealingRounds.lean:report_kind_of_warm_at_of_healing`, leaf 9), and a later honest
proposal a full FG timeout after it is one height above it in its proposer's store
(stock `HealingRounds.lean:round_of_warm_at_of_healing`, leaf 11). -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks

/-- **Leaf 9.** In a constant frame, an honest proposal's height at its own acceptance is
above the justified cache of every honest call holding it in the frame: either the frame is a
top frame and both caches sit at `M - 1`, or the cache is at most `M - 2`. -/
theorem hj_lt_of_frame (hclean : CleanRun r) {lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J)
    {i pB : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    {eB : LogEntry (Family.params (Reads.atCut r (r.2.key B.proposer) i))}
    (hBe : (eventLog r (r.2.key B.proposer) i)[pB]? = some eB)
    (hBlo : lo ≤ evtTime r i) (hBhi : evtTime r i ≤ hi)
    (hpre1 : (fgBeforeCall r (r.2.key B.proposer) i pB).hmax - 1 ≤
      ((fgBeforeCall r (r.2.key B.proposer) i (pB + 1)).σ B.root).h)
    (hpre2 : (fgBeforeCall r (r.2.key B.proposer) i pB).hj <
      ((fgBeforeCall r (r.2.key B.proposer) i (pB + 1)).σ B.root).h)
    {y : V} {j q : Nat} (hq : q < (eventLog r y j).length)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hlo : lo ≤ evtTime r j) (hhi : evtTime r j ≤ hi)
    (hBy : B ∈ (fgBeforeCall r y j q).tree)
    (hBpost : B ∈ (fgBeforeCall r (r.2.key B.proposer) i (pB + 1)).tree) :
    (fgBeforeCall r y j q).hj < ((fgBeforeCall r y j q).σ B.root).h := by
  have hv := hclean.1
  have hi : i < r.2.events.length :=
    (isCall_of_log_index (List.getElem?_eq_some_iff.mp hBe).1).1
  have hj : j < r.2.events.length := (isCall_of_log_index hq).1
  have hyB : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := by
    have h0 : evtTime r i = slotStart r B.slot := by
      simp [evtTime, Model.Run.cutTime, hB.1.1, Model.Event.time, slotStart]
    exact fun hf => hB.2 (r.2.faultyAt_mono (by rw [h0]; linarith only [r.1.ΔAC_pos]) hf)
  have hσ : (fgBeforeCall r (r.2.key B.proposer) i (pB + 1)).σ B.root =
      (fgBeforeCall r y j q).σ B.root :=
    ProtocolBlocks.σ_eq_of_mem (reachable_fgBeforeCall (r := r) _ i (pB + 1))
      (reachable_fgBeforeCall (r := r) y j q) (honestBlocks_coherent hclean).1
      (fgBeforeCall_honestBlocks hv hi hyB) (fgBeforeCall_honestBlocks hv hj hy) hBpost hBy
  rw [hσ] at hpre1 hpre2
  obtain ⟨hMB, htB, -⟩ := hW _ i pB (List.getElem?_eq_some_iff.mp hBe).1 hyB hBlo hBhi
  obtain ⟨hMy, hty, -⟩ := hW y j q hq hy hlo hhi
  have hlt := ProtocolBlocks.hj_lt_hmax_of_reachable (reachable_fgBeforeCall (r := r) y j q)
  by_cases htop : top
  · have h1 := htB.mpr htop
    have h2 := hty.mpr htop
    omega
  · have h2 : (fgBeforeCall r y j q).hmax ≠ (fgBeforeCall r y j q).hj + 1 :=
      fun h => htop (hty.mp h)
    omega

/-- An accepted block call leaves its block held in the store right after the call. -/
theorem mem_fgBeforeCall_of_accepted {y : V} {i p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))} {B : Beacon (Fintype.card V)}
    (he : (eventLog r y i)[p]? = some e) (hb : e.cut = .fg (.block B true)) :
    B ∈ (fgBeforeCall r y i (p + 1)).tree := by
  obtain ⟨-, -, -, -, -, -, hbl, -, -⟩ :=
    Store.onBlock_fields (fgBeforeCall_of_accepted_block he hb)
  change (fgBeforeCall r y i (p + 1)).blocks B.root = some B
  rw [hbl, Function.update_self]
  rfl

/-- **One round of the rise (leaf 11).** In a constant frame, a later honest proposal `X` a
full FG timeout after a warm honest proposal `B` is at least one height above `B` in its
proposer's store after its own acceptance. Every horizon-honest validator's report at `B`'s
close (D2's `report_follow`, given here for `B`) extends `B` and lies below `X`'s actual parent;
below the reader's justified cache (leaf 9) the report is at `B`'s height and yields a row for
`B`'s entry, served to `X`'s proposer before its proposal; a quorum of these rows crosses. -/
theorem round_of_warm {g z : Time}
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hclean : CleanRun r) (hnet : NetService r g z)
    (hrest : ∀ y k, r.2.point.HonestAt y (evtTime r k) → RestartAt r y k → evtTime r k ≤ z →
      evtTime r k ≤ max g 0)
    (hfgT : ep.fgSlots ≤ ep.timeout) (hz : z ≤ r.2.horizon)
    {lo hi : Time} {M N : Nat} {top : Prop} {J : Beacon (Fintype.card V)}
    (hW : FrameWindow r lo hi M top J)
    {i pB : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    {eB : LogEntry (Family.params (Reads.atCut r (r.2.key B.proposer) i))}
    (hBe : (eventLog r (r.2.key B.proposer) i)[pB]? = some eB)
    (hBc : eB.cut = .fg (.block B true))
    (hpre1 : (fgBeforeCall r (r.2.key B.proposer) i pB).hmax - 1 ≤
      ((fgBeforeCall r (r.2.key B.proposer) i (pB + 1)).σ B.root).h)
    (hpre2 : (fgBeforeCall r (r.2.key B.proposer) i pB).hj <
      ((fgBeforeCall r (r.2.key B.proposer) i (pB + 1)).σ B.root).h)
    (hlo : lo ≤ slotStart r B.slot) (hhi : slotStart r (B.slot + 1) + 2 * r.1.ΔAC ≤ hi)
    (hfol : ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
        Goldilocks.Anc (HonestBlocks r) B R ∧
        ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
          ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
            e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
          slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
          ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
            Goldilocks.Anc (HonestBlocks r) R D)
    {k : Nat} {X : Beacon (Fintype.card V)} (hX : HonestProposal r k X)
    (hacc : AcceptAt r (r.2.key X.proposer) k X) (hgap : B.slot + ep.timeout ≤ X.slot)
    (h3 : B.slot + 3 ≤ X.slot) (hXN : X.slot ≤ N) (hkz : evtTime r k ≤ z)
    (hgB : max g 0 ≤ slotStart r B.slot) :
    let st := (Reads.atCut r (r.2.key X.proposer) (k + 1)).node.fg
    B ∈ st.tree ∧ (st.σ B.root).h + 1 ≤ (st.σ X.root).h := by
  intro st
  have hv := hclean.1
  have hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V :=
    hh.2.1.1
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hfg2 := ep.two_le_fgSlots
  have hmono {u w : Nat} (h : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by linarith only [hΔ])
  have hstep1 : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [slotStart]; push_cast; ring
  have hstep3 : slotStart r (B.slot + 3) = slotStart r B.slot + 12 * r.1.ΔAC := by
    simp only [slotStart]; push_cast; ring
  have hti : evtTime r k = slotStart r X.slot := by
    simp [evtTime, Model.Run.cutTime, hX.1.1, Model.Event.time, slotStart]
  have htiB : evtTime r i = slotStart r B.slot := by
    simp [evtTime, Model.Run.cutTime, hB.1.1, Model.Event.time, slotStart]
  have hcBX : slotStart r (B.slot + 1) + 2 * r.1.ΔAC + r.1.ΔAC ≤ slotStart r X.slot := by
    have := hmono h3
    linarith only [this, hstep1, hstep3, hΔ]
  have hkl : k < r.2.events.length := hacc.1
  have hil : i < r.2.events.length :=
    (isCall_of_log_index (List.getElem?_eq_some_iff.mp hBe).1).1
  have hyk : r.2.point.HonestAt (r.2.key X.proposer) (evtTime r k) := fun hf =>
    hX.2 (r.2.faultyAt_mono (by rw [hti]; linarith only [hΔ]) hf)
  have hycB : r.2.point.HonestAt (r.2.key X.proposer)
      (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) := fun hf =>
    hX.2 (r.2.faultyAt_mono (by linarith only [hcBX, hΔ]) hf)
  have hyBi : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := fun hf =>
    hB.2 (r.2.faultyAt_mono (by rw [htiB]; linarith only [hΔ]) hf)
  have hevt0 {k : Nat} (hk : k < r.2.events.length) : 0 ≤ evtTime r k :=
    laws.cutTime_mono 0 (k + 1) (Nat.zero_le _) hk
  have hevt {k k' : Nat} (h : k ≤ k') (hk' : k' < r.2.events.length) :
      evtTime r k ≤ evtTime r k' := laws.cutTime_mono (k + 1) (k' + 1) (by omega) hk'
  have hcoh := honestBlocks_coherent hclean
  have hXpos : 0 < X.slot := by omega
  -- the post-acceptance store of `B` and its height
  let post := fgBeforeCall r (r.2.key B.proposer) i (pB + 1)
  have hBpost : B ∈ post.tree := mem_fgBeforeCall_of_accepted hBe hBc
  have hσB : ∀ x j q, j < r.2.events.length → r.2.point.HonestAt x (evtTime r j) →
      B ∈ (fgBeforeCall r x j q).tree → (fgBeforeCall r x j q).σ B.root = post.σ B.root :=
    fun x j q hj hx hBx => ProtocolBlocks.σ_eq_of_mem (reachable_fgBeforeCall (r := r) x j q)
      (reachable_fgBeforeCall (r := r) _ i (pB + 1)) hcoh.1
      (fgBeforeCall_honestBlocks hv hj hx) (fgBeforeCall_honestBlocks hv hil hyBi) hBx hBpost
  -- `X`'s actual parent, read at its logged proposal call, lies above every report
  obtain ⟨pp, e, ℓ, choice, h, Pr, he, hc, hcall, hprop, hPr, hd, hpar, -⟩ :=
    proposal_parent_logged hX.1 hXpos
  have hPrHB : Pr ∈ HonestBlocks r := fgBeforeCall_honestBlocks hv hkl hyk hPr
  have hrepv : ∀ x, r.2.point.HonestAt x (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ j p Φ E R, ReportEntry r x j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
        Goldilocks.Anc (HonestBlocks r) B R ∧ Goldilocks.Anc (HonestBlocks r) R Pr := by
    intro x hx
    obtain ⟨j, p, Φ, E, R, h1, h2, h3', -, h5, h6, h7, hR⟩ := hfol x hx
    refine ⟨j, p, Φ, E, R, h1, h2, h3', h5, h6, h7, ?_⟩
    obtain ⟨D, -, hDd, hDHB, hRD⟩ := hR _ k hyk e (List.mem_of_getElem? he) ℓ hc hcall choice
      h hprop (by rw [hti]; exact hmono h3) (by rw [hti]; exact hmono hXN)
    obtain rfl : D = Pr := hcoh.1 hDHB hPrHB (congrArg (·.root) (hDd.trans hd.symm))
    exact hRD
  obtain ⟨-, -, -, -, R0, -, -, -, -, -, hBR0, hR0Pr⟩ := hrepv _ hycB
  have hBPr := hBR0.trans hR0Pr
  -- the anchor height bound at `X`'s own acceptance
  set hB0 := (post.σ B.root).h with hhB0
  obtain ⟨pp', Pr', hpar', hPr', hfinal⟩ :=
    anchor_height_of_parent_rows (hB0 - 1) hX.1 hXpos hacc
  have hPr'HB : Pr' ∈ HonestBlocks r := fgBeforeCall_honestBlocks hv hkl hyk hPr'
  obtain rfl : Pr' = Pr := hcoh.1 hPr'HB hPrHB (Option.some.inj (hpar'.symm.trans hpar))
  set st' := fgBeforeCall r (r.2.key X.proposer) k pp' with hst'
  have hreach' := reachable_fgBeforeCall (r := r) (r.2.key X.proposer) k pp'
  have hsub' : st'.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hkl hyk
  have hBPr' : st'.Anc B Pr' := ProtocolBlocks.anc_of_anc_universe hreach' hcoh hsub' hBPr hPr'
  have hBst' : B ∈ st'.tree := by
    rcases Relation.ReflTransGen.cases_head hBPr' with hh' | ⟨Z, hBZ, -⟩
    · exact hh' ▸ hPr'
    · exact hBZ.1
  have hσB' : st'.σ B.root = post.σ B.root := hσB _ k pp' hkl hyk hBst'
  have hB1 : 1 ≤ hB0 := by omega
  obtain ⟨hsubk, hσk⟩ := fgBeforeCall_sub_atCut (r := r) (y := r.2.key X.proposer) (q := pp')
    (Nat.lt_succ_self k)
  have hgoal := hfinal ?_
  · refine ⟨hsubk hBst', ?_⟩
    rw [show st.σ B.root = st'.σ B.root from hσk B hBst', hσB']
    change hB0 + 1 ≤ (st.σ X.root).h
    change hB0 - 1 + 2 ≤ (st.σ X.root).h at hgoal
    omega
  -- the parent is already high, or every horizon-honest report gives a row for its entry
  have hle : hB0 ≤ (st'.σ Pr'.root).h := by
    have := Healing.h_le_of_store_anc hreach' hBPr'
    rwa [hσB'] at this
  change hB0 - 1 + 2 ≤ (st'.σ Pr'.root).h ∨ _
  by_cases hhigh : hB0 - 1 + 2 ≤ (st'.σ Pr'.root).h
  · exact Or.inl hhigh
  right
  have hPh : (st'.σ Pr'.root).h = (st'.σ B.root).h := by
    rw [hσB', ← hhB0]
    omega
  have hTh := Healing.Th_eq_of_anc hreach' hBPr' hPh
  have hThS : (st'.σ Pr'.root).ThSlot = (st'.σ B.root).ThSlot :=
    ProtocolBlocks.ThSlot_eq_of_anc hreach' hBPr' hPh
  have hThB : (st'.σ B.root).ThSlot ≤ B.slot := ProtocolBlocks.ThSlot_le_slot hreach' hBst'
  have hP2 : (st'.σ Pr'.root).h = hB0 := by rw [hPh, hσB', ← hhB0]
  refine ⟨by omega, by omega, ?_⟩
  classical
  refine ⟨Finset.univ.filter fun v => r.2.point.HonestAt (r.2.key v) r.2.horizon, ?_, ?_⟩
  · change (2 * Fintype.card V + 2) / 3 ≤ _
    convert horizon_honest_quorum hh
  intro v hvS
  rw [Finset.mem_filter] at hvS
  have hxh : r.2.point.HonestAt (r.2.key v) r.2.horizon := hvS.2
  have hcBz : slotStart r (B.slot + 1) + 2 * r.1.ΔAC ≤ r.2.horizon := by
    linarith only [hcBX, hti, hkz, hz, hΔ]
  have hxc : r.2.point.HonestAt (r.2.key v) (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) :=
    fun hf => hxh (r.2.faultyAt_mono hcBz hf)
  obtain ⟨j, p, Φ, E, R, hrep, hRΦ, hRE, hjlo, hjhi, hBR, hRPr⟩ := hrepv _ hxc
  obtain ⟨e', he', ℓ', hc', hcall', hΦ, hEr⟩ := hrep
  have hpl : p < (eventLog r (r.2.key v) j).length := (List.getElem?_eq_some_iff.mp he').1
  have hjl : j < r.2.events.length := (isCall_of_log_index hpl).1
  have hxj : r.2.point.HonestAt (r.2.key v) (evtTime r j) :=
    fun hf => hxc (r.2.faultyAt_mono hjhi hf)
  set stv := fgBeforeCall r (r.2.key v) j p with hstv
  have hreachv := reachable_fgBeforeCall (r := r) (r.2.key v) j p
  have hsubv : stv.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hjl hxj
  have hRst : R ∈ stv.tree := by
    rw [← hΦ, report_frame_eq_replay he' hc' hcall', Store.toFrame_tree] at hRΦ
    exact hRΦ.1
  have hBRv : stv.Anc B R := ProtocolBlocks.anc_of_anc_universe hreachv hcoh hsubv hBR hRst
  have hBstv : B ∈ stv.tree := by
    rcases Relation.ReflTransGen.cases_head hBRv with hh' | ⟨Z, hBZ, -⟩
    · exact hh' ▸ hRst
    · exact hBZ.1
  have hRPr' : st'.Anc R Pr' := ProtocolBlocks.anc_of_anc_universe hreach' hcoh hsub' hRPr hPr'
  have hRst' : R ∈ st'.tree := by
    rcases Relation.ReflTransGen.cases_head hRPr' with hh' | ⟨Z, hRZ, -⟩
    · exact hh' ▸ hPr'
    · exact hRZ.1
  have hσR : stv.σ R.root = st'.σ R.root :=
    ProtocolBlocks.σ_eq_of_mem hreachv hreach' hcoh.1 hsubv hsub' hRst hRst'
  have hσBv : stv.σ B.root = post.σ B.root := hσB _ j p hjl hxj hBstv
  have hRh : (stv.σ R.root).h = (stv.σ B.root).h := by
    have h1 := Healing.h_le_of_store_anc hreachv hBRv
    have h2 := Healing.h_le_of_store_anc hreach' hRPr'
    rw [hσR] at h1 ⊢
    rw [hσBv, ← hhB0] at h1 ⊢
    change (st'.σ R.root).h ≤ (st'.σ Pr'.root).h at h2
    rw [hPh, hσB', ← hhB0] at h2
    omega
  have hlt := hj_lt_of_frame hclean hW hB hBe (htiB ▸ hlo)
    (by rw [htiB]; linarith only [hstep1, hhi, hΔ]) hpre1 hpre2 hpl hxj (hlo.trans hjlo)
    (hjhi.trans hhi) hBstv hBpost
  rw [← hRh] at hlt
  obtain ⟨k', hk', a, hs, hah, haT⟩ := report_row_of_above_hj hclean hfault
    (⟨e', he', ℓ', hc', hcall', hΦ, hEr⟩ : ReportEntry r (r.2.key v) j p Φ E)
    hRst hRE hxj hlt
  -- the row, served to `X`'s proposer before its proposal
  have hkl' : k' < r.2.events.length := by obtain ⟨_, hk, _⟩ := hs; exact hk
  have hxk : r.2.point.HonestAt (r.2.key v) (evtTime r k') := fun hf =>
    hxj (r.2.faultyAt_mono (hevt hk' hjl) hf)
  have hcallX : IsCall r (r.2.key X.proposer) k :=
    ⟨hkl, by obtain ⟨-, e, he, -⟩ := hacc; exact List.ne_nil_of_mem he⟩
  have hτ : max g 0 ≤ max (evtTime r k') g :=
    max_le (le_max_right _ _) ((hevt0 hkl').trans (le_max_left _ _))
  have hdl := deadline_le_of_restarts hv hrest hkl hyk hkz (δ := r.1.ΔFG) hτ
  have hτc : max (evtTime r k') g ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC :=
    max_le ((hevt hk' hjl).trans hjhi) (by linarith only [le_max_left g 0, hgB, hstep1, hΔ])
  have hFG : r.1.ΔFG ≤ ((4 * ep.fgSlots - 6 : ℕ) : Time) * r.1.ΔAC := hh.2.2.1
  rw [Nat.cast_sub (by omega : 6 ≤ 4 * ep.fgSlots)] at hFG
  push_cast at hFG
  have hfT : (ep.fgSlots : Time) ≤ ep.timeout := by exact_mod_cast hfgT
  have hgapT : (B.slot : Time) + ep.timeout ≤ X.slot := by exact_mod_cast hgap
  have e1 : 4 * r.1.ΔAC * ((B.slot : Time) + ep.timeout) ≤ 4 * r.1.ΔAC * X.slot :=
    mul_le_mul_of_nonneg_left hgapT (by linarith only [hΔ])
  have e2 : r.1.ΔAC * (ep.fgSlots : Time) ≤ r.1.ΔAC * ep.timeout :=
    mul_le_mul_of_nonneg_left hfT hΔ.le
  have hXs : slotStart r X.slot = 4 * r.1.ΔAC * X.slot := rfl
  have hBs : slotStart r B.slot = 4 * r.1.ΔAC * B.slot := rfl
  have hd' : deadline r (r.2.key X.proposer) k (max (evtTime r k') g) r.1.ΔFG ≤ evtTime r k := by
    rw [hti]
    linarith only [hdl, hτc, hFG, e1, e2, hstep1, hXs, hBs]
  obtain ⟨k'', hk'', hproc⟩ := served_row_processed hnet hxk hs hyk hcallX hkz hd'
  have hTv : (stv.σ R.root).Th = (st'.σ Pr'.root).Th := by
    rw [Healing.Th_eq_of_anc hreachv hBRv hRh, hσBv, ← hσB', ← hTh]
  refine ⟨a, k'', signAt_val hs, ?_, ?_, hk'', hproc⟩
  · rw [hah, hRh, hσBv, ← hhB0, hP2]
  · rw [haT, hTv]

/-- A frame window restricts to every subinterval. -/
theorem FrameWindow.mono {lo hi lo' hi' : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (h : FrameWindow r lo hi M top J) (hlo : lo ≤ lo')
    (hhi : hi' ≤ hi) : FrameWindow r lo' hi' M top J :=
  fun y i p hp hy h1 h2 => h y i p hp hy (hlo.trans h1) (h2.trans hhi)

/-- Nonfinal progress puts an honest proposal in every complete progress window. -/
theorem honest_proposal_after {cap : Capability} (hc : cap = .available ∨ cap = .stable)
    {X : ℕ+} {ready stop t : Time} (hv : (epbsSystem ep V).Valid r)
    (hp : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) cap X ready stop r)
    (ht : max ready 0 ≤ t) (hstop : t + (X : Time) * (4 * r.1.ΔAC) ≤ stop)
    (hhor : t + (X : Time) * (4 * r.1.ΔAC) + r.1.ΔAC ≤ r.2.horizon) :
    ∃ i B, HonestProposal r i B ∧ t < slotStart r B.slot ∧
      slotStart r B.slot ≤ t + (X : Time) * (4 * r.1.ΔAC) := by
  have hΔ := r.1.ΔAC_pos
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  obtain ⟨u, hafter, hup, ⟨k, hk⟩, hkeys⟩ := exists_ready_proposer_slot_of_nonfinal_prog hc hp
    ht hstop (by linarith only [hhor, hΔ])
  obtain ⟨hreadyk, hhonest⟩ := hkeys k hk
  have hu0 : 0 < u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, slotStart, Nat.cast_zero, mul_zero] at hafter
    linarith only [hafter, ht0]
  have hlook : slotStart r u + r.1.ΔAC ≤ r.2.horizon := by linarith only [hup, hhor]
  obtain ⟨i, B, hprop, hkey, hBu⟩ := exists_proposed_of_ready hu0 hk hv
    ⟨by linarith only [hafter, ht0], by linarith only [hlook, hΔ], hreadyk⟩
  refine ⟨i, B, ⟨hprop, ?_⟩, hBu ▸ hafter, hBu ▸ hup⟩
  change r.2.point.HonestAt (r.2.key k) (min (slotStart r u + r.1.ΔAC) r.2.horizon) at hhonest
  simpa only [hkey, hBu, min_eq_left hlook] using hhonest

/-- **The rise in a constant frame.** In a frame window `[a, hi]` holding a warm-up, an honest
opening and `n` timeout-spaced rounds, with `n` rounds enough to lift the proposal height
bound `M - 1` (or `M` in a top frame) above `H`, some horizon-honest validator signs above `H`
by `hi` (stock `HealingEdges.lean:rise_reset_rounds_within_of`). Proposals come from nonfinal
progress; D2's `proposal_height` and `report_follow` are given for this run. -/
theorem rise_signs {g z : Time} (hrun : HealthyRun r g) (hnet : NetService r g z)
    (hrest : ∀ y k, r.2.point.HonestAt y (evtTime r k) → RestartAt r y k → evtTime r k ≤ z →
      evtTime r k ≤ max g 0)
    (hz : z ≤ r.2.horizon) (hfgT : ep.fgSlots ≤ ep.timeout) (h3 : 3 ≤ ep.timeout)
    (hph : ∀ lo hi M top J, FrameWindow r lo hi M top J → ∀ i B, Proposed ep r i B →
      lo ≤ evtTime r i → evtTime r i ≤ hi →
      let y := r.2.key B.proposer
      r.2.point.HonestAt y (evtTime r i) →
      (r.2.point.faultyAt (evtTime r i)).card <
        2 * (Family.params (Reads.atCut r y i)).toParams.fg.q - Fintype.card V →
      ∃ p e o, (eventLog r y i)[p]? = some e ∧
        e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) ∧
        let pre := fgBeforeCall r y i p
        let post := fgBeforeCall r y i (p + 1)
        pre.hmax - 1 ≤ (post.σ B.root).h ∧ pre.hj < (post.σ B.root).h)
    (hrf : ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ z →
      ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧ Goldilocks.Anc (HonestBlocks r) B R ∧
        ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
        ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
          e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
        slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
        ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
          Goldilocks.Anc (HonestBlocks r) R D)
    {cap : Capability} (hc : cap = .available ∨ cap = .stable) {X : ℕ+} {ready stop : Time}
    (hp : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) cap X ready stop r)
    {a hi : Time} {M : Nat} {top : Prop} {J : Beacon (Fintype.card V)}
    (hW : FrameWindow r a hi M top J) (hga : max g 0 + 4 * r.1.ΔAC ≤ a)
    (hra : max ready 0 ≤ a) (hhis : hi ≤ stop) (hhiz : hi ≤ z) {s₀ n H : Nat}
    (hs₀ : a ≤ slotStart r s₀)
    (hbud : slotStart r (s₀ + 2 * ep.k + X + n * (ep.timeout + X) + 1) + 2 * r.1.ΔAC ≤ hi)
    (hMn : ¬ top → H + 2 ≤ M + n) (htop : top → H + 1 ≤ M + n) :
    ∃ y j att, r.2.point.HonestAt y r.2.horizon ∧ SignAt r y j att ∧ H < att.h ∧
      evtTime r j ≤ hi := by
  have hclean := hrun.1
  have hh := hrun.2.2
  have hv := hclean.1
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have h4 : (0 : Time) < 4 * r.1.ΔAC := by linarith only [hΔ]
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hevt0 {k : Nat} (hk : k < r.2.events.length) : 0 ≤ evtTime r k :=
    laws.cutTime_mono 0 (k + 1) (Nat.zero_le _) hk
  have hevt {k k' : Nat} (h : k ≤ k') (hk' : k' < r.2.events.length) :
      evtTime r k ≤ evtTime r k' := laws.cutTime_mono (k + 1) (k' + 1) (by omega) hk'
  have hsle {u w : Nat} : slotStart r u ≤ slotStart r w ↔ u ≤ w := by
    unfold slotStart
    rw [mul_le_mul_iff_of_pos_left h4]
    exact_mod_cast Iff.rfl
  have hsadd (u m : Nat) : slotStart r (u + m) = slotStart r u + 4 * r.1.ΔAC * m := by
    simp only [slotStart]; push_cast; ring
  have hcoh := honestBlocks_coherent hclean
  have hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V :=
    hh.2.1.1
  have h3f : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
    exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
      linarith only [hfault])
  have hzh : hi ≤ r.2.horizon := hhiz.trans hz
  have hevtB {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) :
      evtTime r i = slotStart r B.slot := by
    simp [evtTime, Model.Run.cutTime, hB.1.1, Model.Event.time, slotStart]
  have hhonB {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) :
      r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := fun hf =>
    hB.2 (r.2.faultyAt_mono (by rw [hevtB hB]; linarith only [hΔ]) hf)
  -- the own acceptance of an honest proposal in the window
  have good : ∀ i B, HonestProposal r i B → a ≤ slotStart r B.slot → slotStart r B.slot ≤ hi →
      ∃ pB eB, (eventLog r (r.2.key B.proposer) i)[pB]? = some eB ∧
        eB.cut = .fg (.block B true) ∧
        (fgBeforeCall r (r.2.key B.proposer) i pB).hmax - 1 ≤
          ((fgBeforeCall r (r.2.key B.proposer) i (pB + 1)).σ B.root).h ∧
        (fgBeforeCall r (r.2.key B.proposer) i pB).hj <
          ((fgBeforeCall r (r.2.key B.proposer) i (pB + 1)).σ B.root).h := by
    intro i B hB h1 h2
    have hcard : (r.2.point.faultyAt (evtTime r i)).card <
        2 * (Family.params (Reads.atCut r (r.2.key B.proposer) i)).toParams.fg.q -
          Fintype.card V := by
      change _ < 2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V
      have := Finset.card_le_card (r.2.point.faultyAt_mono
        (show evtTime r i ≤ r.2.horizon by rw [hevtB hB]; exact h2.trans hzh))
      change _ ≤ r.2.point.faultCount r.2.horizon at this
      omega
    have hx := hph a hi M top J hW i B hB.1
      (by rw [hevtB hB]; exact h1) (by rw [hevtB hB]; exact h2) (hhonB hB) hcard
    obtain ⟨p, e, o, he, ho, hc, hpp⟩ := hx
    exact ⟨p, e, he, hc, hpp.1, hpp.2⟩
  -- a horizon-honest validator exists
  have hhv : ∀ (w : Fin (Fintype.card V)), ∃ v, r.2.point.HonestAt (r.2.key v) r.2.horizon := by
    intro w
    classical
    have hq := horizon_honest_quorum hh
    have hn := Fin.pos w
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter
      fun v => r.2.point.HonestAt (r.2.key v) r.2.horizon).card by omega)
    exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  -- a proposal already above `H` makes a horizon-honest reporter sign above `H`
  have finish : ∀ i B pB (eB : LogEntry (Family.params (Reads.atCut r (r.2.key B.proposer) i))),
      HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot →
      slotStart r (B.slot + 1) + 2 * r.1.ΔAC ≤ hi →
      (eventLog r (r.2.key B.proposer) i)[pB]? = some eB → eB.cut = .fg (.block B true) →
      H + 1 ≤ ((fgBeforeCall r (r.2.key B.proposer) i (pB + 1)).σ B.root).h →
      ∃ y j att, r.2.point.HonestAt y r.2.horizon ∧ SignAt r y j att ∧ H < att.h ∧
        evtTime r j ≤ hi := by
    intro i B pB eB hB hwarm hcl hBe hBc hhigh
    obtain ⟨v, hvh⟩ := hhv B.proposer
    have hil : i < r.2.events.length :=
      (isCall_of_log_index (List.getElem?_eq_some_iff.mp hBe).1).1
    obtain ⟨j, p, Φ, E, R, hrep, hRΦ, hRE, -, -, hjhi, hBR, -⟩ :=
      hrf s₀ (B.slot + 1) M top J (hW.mono hs₀ hcl) (hga.trans hs₀) (hcl.trans hhiz) i B hB
        hwarm le_rfl (r.2.key v) (fun hf => hvh (r.2.faultyAt_mono (hcl.trans hzh) hf))
    have hrep' := hrep
    obtain ⟨e', he', ℓ', hc', hcall', hΦ, -⟩ := hrep'
    have hpl : p < (eventLog r (r.2.key v) j).length := (List.getElem?_eq_some_iff.mp he').1
    have hjl : j < r.2.events.length := (isCall_of_log_index hpl).1
    have hxj : r.2.point.HonestAt (r.2.key v) (evtTime r j) :=
      fun hf => hvh (r.2.faultyAt_mono (hjhi.trans (hcl.trans hzh)) hf)
    have hreachv := reachable_fgBeforeCall (r := r) (r.2.key v) j p
    have hsubv := fgBeforeCall_honestBlocks hv hjl hxj (p := p)
    have hRst : R ∈ (fgBeforeCall r (r.2.key v) j p).tree := by
      rw [← hΦ, report_frame_eq_replay he' hc' hcall', Store.toFrame_tree] at hRΦ
      exact hRΦ.1
    have hBRv := ProtocolBlocks.anc_of_anc_universe hreachv hcoh hsubv hBR hRst
    have hBstv : B ∈ (fgBeforeCall r (r.2.key v) j p).tree := by
      rcases Relation.ReflTransGen.cases_head hBRv with hh' | ⟨Z, hBZ, -⟩
      · exact hh' ▸ hRst
      · exact hBZ.1
    have hσ : (fgBeforeCall r (r.2.key v) j p).σ B.root =
        (fgBeforeCall r (r.2.key B.proposer) i (pB + 1)).σ B.root :=
      ProtocolBlocks.σ_eq_of_mem hreachv (reachable_fgBeforeCall (r := r) _ i (pB + 1)) hcoh.1
        hsubv (fgBeforeCall_honestBlocks hv hil (hhonB hB)) hBstv
        (mem_fgBeforeCall_of_accepted hBe hBc)
    have hle := Healing.h_le_of_store_anc hreachv hBRv
    rw [hσ] at hle
    obtain ⟨k, hk, att, hs, hatt⟩ := report_signs_at_height hrep hRst hRE (h := H + 1)
      (hhigh.trans hle)
    exact ⟨r.2.key v, k, att, hvh, hs, by omega, (hevt hk hjl).trans (hjhi.trans hcl)⟩
  have hT1 : 1 ≤ ep.timeout := by omega
  have hk2 := ep.two_le_k
  -- each round lifts the height by one
  have iter : ∀ m i B pB
      (eB : LogEntry (Family.params (Reads.atCut r (r.2.key B.proposer) i))),
      HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot →
      slotStart r (B.slot + m * (ep.timeout + X) + 1) + 2 * r.1.ΔAC ≤ hi →
      (eventLog r (r.2.key B.proposer) i)[pB]? = some eB → eB.cut = .fg (.block B true) →
      (fgBeforeCall r (r.2.key B.proposer) i pB).hmax - 1 ≤
        ((fgBeforeCall r (r.2.key B.proposer) i (pB + 1)).σ B.root).h →
      (fgBeforeCall r (r.2.key B.proposer) i pB).hj <
        ((fgBeforeCall r (r.2.key B.proposer) i (pB + 1)).σ B.root).h →
      H + 1 ≤ ((fgBeforeCall r (r.2.key B.proposer) i (pB + 1)).σ B.root).h + m →
      ∃ y j att, r.2.point.HonestAt y r.2.horizon ∧ SignAt r y j att ∧ H < att.h ∧
        evtTime r j ≤ hi := by
    intro m
    induction m with
    | zero =>
      intro i B pB eB hB hwarm hbd hBe hBc _ _ hH
      exact finish i B pB eB hB hwarm (by simpa using hbd) hBe hBc (by simpa using hH)
    | succ m ih =>
      intro i B pB eB hB hwarm hbd hBe hBc hpre1 hpre2 hH
      have hcl : slotStart r (B.slot + 1) + 2 * r.1.ΔAC ≤ hi := by
        have := hsle.mpr (show B.slot + 1 ≤ B.slot + (m + 1) * (ep.timeout + X) + 1 by omega)
        linarith only [this, hbd]
      by_cases hhigh : H + 1 ≤ ((fgBeforeCall r (r.2.key B.proposer) i (pB + 1)).σ B.root).h
      · exact finish i B pB eB hB hwarm hcl hBe hBc hhigh
      -- the next honest proposal, a full timeout later
      have hbd' : slotStart r (B.slot + ep.timeout + X) + 4 * r.1.ΔAC ≤ hi := by
        have h1 := hsle.mpr (show B.slot + ep.timeout + X + 1 ≤
          B.slot + (m + 1) * (ep.timeout + X) + 1 by rw [Nat.succ_mul]; omega)
        have h2 := hsadd (B.slot + ep.timeout + X) 1
        push_cast at h2
        linarith only [h1, h2, hbd, hΔ]
      have hBa : a ≤ slotStart r B.slot := hs₀.trans (hsle.mpr (by omega))
      have htX : slotStart r (B.slot + ep.timeout) - 1 + (X : Time) * (4 * r.1.ΔAC) =
          slotStart r (B.slot + ep.timeout + X) - 1 := by
        rw [hsadd (B.slot + ep.timeout) X]; ring
      have hTt : slotStart r B.slot + 4 * r.1.ΔAC ≤ slotStart r (B.slot + ep.timeout) := by
        have h1 := hsle.mpr (show B.slot + 1 ≤ B.slot + ep.timeout by omega)
        have h2 := hsadd B.slot 1
        push_cast at h2
        linarith only [h1, h2]
      obtain ⟨k, Y, hY, hYlo, hYhi⟩ := honest_proposal_after hc hv hp
        (t := slotStart r (B.slot + ep.timeout) - 1)
        (by have hΔ1 : (1 : Time) ≤ r.1.ΔAC := hΔ
            linarith only [hra, hBa, hTt, hΔ1]) (by rw [htX]; linarith only [hbd', hhis, hΔ])
        (by rw [htX]; linarith only [hbd', hzh, hΔ])
      have hYs1 : B.slot + ep.timeout ≤ Y.slot :=
        hsle.mp (Int.le_of_sub_one_lt hYlo)
      have hYs2 : Y.slot < B.slot + ep.timeout + X := by
        by_contra! hn
        have := hsle.mpr hn
        linarith only [this, hYhi, htX]
      have hYa : a ≤ slotStart r Y.slot := hBa.trans (hsle.mpr (by omega))
      have hYN : slotStart r Y.slot + 2 * r.1.ΔAC ≤ hi := by
        have := hsle.mpr hYs2.le
        linarith only [this, hbd', hΔ]
      obtain ⟨pY, eY, hYe, hYc, hY1, hY2⟩ := good k Y hY hYa (by linarith only [hYN, hΔ])
      have hkl : k < r.2.events.length :=
        (isCall_of_log_index (List.getElem?_eq_some_iff.mp hYe).1).1
      have hil : i < r.2.events.length :=
        (isCall_of_log_index (List.getElem?_eq_some_iff.mp hBe).1).1
      have hacc : AcceptAt r (r.2.key Y.proposer) k Y :=
        ⟨hkl, eY, List.mem_of_getElem? hYe, hYc⟩
      obtain ⟨hBk, hσY⟩ := round_of_warm hh hclean hnet hrest hfgT hz hW hB hBe hBc hpre1 hpre2
        hBa hcl (hrf s₀ Y.slot M top J (hW.mono hs₀ hYN) (hga.trans hs₀) (hYN.trans hhiz) i B hB
          hwarm (by omega)) hY hacc hYs1 (by omega) le_rfl
        (by rw [hevtB hY]; linarith only [hYN, hhiz, hΔ])
        (by linarith only [hga, hBa, hΔ])
      have hyk := hhonB hY
      have hsubAt : (Reads.atCut r (r.2.key Y.proposer) (k + 1)).node.fg.tree ⊆
          HonestBlocks r := fun C hC =>
        ⟨_, k + 1, evtTime r k, hkl, hevt0 hkl, fun n hn => hevt (by omega) hkl, hyk, hC⟩
      have hσB : (Reads.atCut r (r.2.key Y.proposer) (k + 1)).node.fg.σ B.root =
          (fgBeforeCall r (r.2.key B.proposer) i (pB + 1)).σ B.root :=
        ProtocolBlocks.σ_eq_of_mem (reachable_atCut (r := r) _ (k + 1))
          (reachable_fgBeforeCall (r := r) _ i (pB + 1)) hcoh.1 hsubAt
          (fgBeforeCall_honestBlocks hv hil (hhonB hB)) hBk (mem_fgBeforeCall_of_accepted hBe hBc)
      have hσY' : (Reads.atCut r (r.2.key Y.proposer) (k + 1)).node.fg.σ Y.root =
          (fgBeforeCall r (r.2.key Y.proposer) k (pY + 1)).σ Y.root :=
        (fgBeforeCall_sub_atCut (r := r) (q := pY + 1) (Nat.lt_succ_self k)).2 Y
          (mem_fgBeforeCall_of_accepted hYe hYc)
      rw [hσB, hσY'] at hσY
      refine ih k Y pY eY hY (by omega) ?_ hYe hYc hY1 hY2 (by omega)
      have := hsle.mpr (show Y.slot + m * (ep.timeout + X) + 1 ≤
        B.slot + (m + 1) * (ep.timeout + X) + 1 by rw [Nat.succ_mul]; omega)
      linarith only [this, hbd]
  -- the honest opening after the warm-up
  have hΔ1 : (1 : Time) ≤ r.1.ΔAC := hΔ
  have hs2k : slotStart r s₀ + 4 * r.1.ΔAC ≤ slotStart r (s₀ + 2 * ep.k) := by
    have h1 := hsle.mpr (show s₀ + 1 ≤ s₀ + 2 * ep.k by omega)
    have h2 := hsadd s₀ 1
    push_cast at h2
    linarith only [h1, h2]
  have htX : slotStart r (s₀ + 2 * ep.k) - 1 + (X : Time) * (4 * r.1.ΔAC) =
      slotStart r (s₀ + 2 * ep.k + X) - 1 := by
    rw [hsadd (s₀ + 2 * ep.k) X]; ring
  have hbd0 : slotStart r (s₀ + 2 * ep.k + X) + 4 * r.1.ΔAC ≤ hi := by
    have h1 := hsle.mpr (show s₀ + 2 * ep.k + X + 1 ≤
      s₀ + 2 * ep.k + X + n * (ep.timeout + X) + 1 by omega)
    have h2 := hsadd (s₀ + 2 * ep.k + X) 1
    push_cast at h2
    linarith only [h1, h2, hbud, hΔ]
  obtain ⟨i, B, hB, hBlo, hBhi⟩ := honest_proposal_after hc hv hp
    (t := slotStart r (s₀ + 2 * ep.k) - 1)
    (by linarith only [hra, hs₀, hs2k, hΔ1]) (by rw [htX]; linarith only [hbd0, hhis, hΔ])
    (by rw [htX]; linarith only [hbd0, hzh, hΔ])
  have hBs1 : s₀ + 2 * ep.k ≤ B.slot := hsle.mp (Int.le_of_sub_one_lt hBlo)
  have hBs2 : B.slot < s₀ + 2 * ep.k + X := by
    by_contra! hn
    have := hsle.mpr hn
    linarith only [this, hBhi, htX]
  have hBa : a ≤ slotStart r B.slot := hs₀.trans (hsle.mpr (by omega))
  have hBhi' : slotStart r B.slot ≤ hi := by
    have := hsle.mpr hBs2.le
    linarith only [this, hbd0, hΔ]
  obtain ⟨pB, eB, hBe, hBc, h1, h2⟩ := good i B hB hBa hBhi'
  obtain ⟨hM, htB, -⟩ := hW _ i pB (List.getElem?_eq_some_iff.mp hBe).1 (hhonB hB)
    (by rw [hevtB hB]; exact hBa) (by rw [hevtB hB]; exact hBhi')
  refine iter n i B pB eB hB hBs1 ?_ hBe hBc h1 h2 ?_
  · have := hsle.mpr (show B.slot + n * (ep.timeout + X) + 1 ≤
      s₀ + 2 * ep.k + X + n * (ep.timeout + X) + 1 by omega)
    linarith only [this, hbud]
  · by_cases ht : top
    · have := htB.mpr ht
      have := htop ht
      omega
    · have := hMn ht
      omega

/-- The snapshot cut is at most three slots after GST. -/
theorem resetCut_bounds (g : Time) :
    max g 0 ≤ resetCut r g ∧ resetCut r g ≤ max g 0 + 12 * r.1.ΔAC := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith only [hΔ]
  have hq : 0 ≤ max g 0 / (4 * r.1.ΔAC) := Int.ediv_nonneg (le_max_right g 0) hL.le
  have hmod := Int.emod_lt_of_pos (max g 0) hL
  have hmod₀ := Int.emod_nonneg (max g 0) hL.ne'
  have hdiv := Int.emod_add_mul_ediv (max g 0) (4 * r.1.ΔAC)
  change max g 0 ≤ 4 * r.1.ΔAC * (((max g 0 / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Time) ∧
    4 * r.1.ΔAC * (((max g 0 / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Time) ≤
      max g 0 + 12 * r.1.ΔAC
  push_cast
  rw [Int.toNat_of_nonneg hq]
  constructor <;> nlinarith only [hΔ, hmod, hmod₀, hdiv]

/-- **The bounded reset from progress through heal.** On a healthy run with nonfinal
progress through heal and service through the horizon, an honest signature above the
snapshot height, hence a reset strictly after the snapshot, occurs within the reset
coefficient (stock `HealingEdges.lean:exists_reset_within`, `PreparationReset.lean:204–220`).
D2's `proposal_height` and `report_follow` are the `ACHealing` fields. -/
theorem reset_within_of_rise
    (hph : ∀ (r : (epbsSystem ep V).Run), CleanRun r → ∀ lo hi M top J,
      FrameWindow r lo hi M top J → ∀ i B, Proposed ep r i B →
      lo ≤ evtTime r i → evtTime r i ≤ hi →
      let y := r.2.key B.proposer
      r.2.point.HonestAt y (evtTime r i) →
      (r.2.point.faultyAt (evtTime r i)).card <
        2 * (Family.params (Reads.atCut r y i)).toParams.fg.q - Fintype.card V →
      ∃ p e o, (eventLog r y i)[p]? = some e ∧
        e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) ∧
        let pre := fgBeforeCall r y i p
        let post := fgBeforeCall r y i (p + 1)
        pre.hmax - 1 ≤ (post.σ B.root).h ∧ pre.hj < (post.σ B.root).h)
    (hrf : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
        Goldilocks.Anc (HonestBlocks r) B R ∧
        ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
        ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
          e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
        slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
        ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
          Goldilocks.Anc (HonestBlocks r) R D)
    (hservice : ∀ (r : (epbsSystem ep V).Run) g z, HealthyRun r g → z ≤ r.2.horizon →
      NetService r g z ∧ CatchRun r g (2 * r.1.ΔAC) ∧
        ∀ y i, r.2.point.HonestAt y (evtTime r i) → RestartAt r y i → evtTime r i ≤ z →
          evtTime r i ≤ max g 0) :
    ∀ (r : (epbsSystem ep V).Run) g cap (X : ℕ+),
      (cap = .available ∨ cap = .stable) → 3 * ep.fgSlots ≤ ep.timeout → HealthyRun r g →
      let S := epbsSystem ep V
      let K := epbsContract ep
      let heal := S.heal K cap X g r
      S.prog (epbsProgress ep V) K cap X (S.ready K g r) heal r → heal ≤ r.2.horizon →
      ∃ a, IsReset r g a ∧ resetCut r g < a ∧
        a ≤ S.ready K g r + (resetCoeff ep X : Time) * r.1.ΔAC := by
  intro r g cap X hc h3fg hrun S K heal hp hzh
  have hclean := hrun.1
  have hv := hclean.1
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hΔ1 : (1 : Time) ≤ r.1.ΔAC := hΔ
  have hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V :=
    hrun.2.2.2.1.1
  have hfg2 := ep.two_le_fgSlots
  have hready : S.ready K g r = max g 0 + 19 * r.1.ΔAC + 1 := rfl
  have hheal : heal = max g 0 + ((epbsContract ep).params.heal cap X : Time) * r.1.ΔAC := rfl
  have hfit : ((19 + (resetCoeff ep X + 8 * ep.k + 4 * (X : Nat) + 34) + 3 : Nat) : Time) ≤
      ((epbsContract ep).params.heal cap X : Time) := by
    exact_mod_cast resetCoeff_fits ep X cap h3fg
  push_cast at hfit
  have hk0 : (0 : Time) ≤ (ep.k : Time) * r.1.ΔAC := mul_nonneg (Nat.cast_nonneg _) hΔ.le
  have hX0 : (0 : Time) ≤ ((X : Nat) : Time) * r.1.ΔAC := mul_nonneg (Nat.cast_nonneg _) hΔ.le
  have hR0 : (0 : Time) ≤ (resetCoeff ep X : Time) * r.1.ΔAC :=
    mul_nonneg (Nat.cast_nonneg _) hΔ.le
  have hTh : S.ready K g r + (resetCoeff ep X : Time) * r.1.ΔAC ≤ heal := by
    rw [hready, hheal]
    nlinarith only [mul_le_mul_of_nonneg_right hfit hΔ.le, hk0, hX0, hΔ1]
  set T := S.ready K g r + (resetCoeff ep X : Time) * r.1.ΔAC with hT
  have hTz : T ≤ r.2.horizon := hTh.trans hzh
  obtain ⟨hnet, hcatch, hrest⟩ := hservice r g T hrun hTz
  obtain ⟨hcut, hcut2⟩ := resetCut_bounds (r := r) g
  have hczT : resetCut r g ≤ T := by linarith only [hcut2, hready, hR0, hΔ]
  have hczh : resetCut r g ≤ r.2.horizon := hczT.trans hTz
  suffices hs : ∃ y j att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r j)) ∧
      SignAt r y j att ∧ resetHeight r g < att.h ∧ evtTime r j ≤ T from
    exists_after_snapshot_reset_of_high hv hfault hczh hs
  by_cases hn : ∃ a, IsReset r g a ∧ a ≤ T
  · obtain ⟨a, ⟨⟨y, j, att, hy, hs, hh', hj⟩, -⟩, haT⟩ := hn
    exact ⟨y, j, att, hy, hs, by omega, hj ▸ haT⟩
  -- otherwise the frame is constant on one of four key windows
  set base := resetHeight r g with hbase
  let ρ : Nat := ep.timeout + X
  let L0 : Nat := 2 * ep.k + X + 2
  let nr : Nat → Nat := fun key =>
    if key = 2 * base then 2 else if key = 2 * base + 3 then 0 else 1
  let len : Nat → Time := fun key => 4 * r.1.ΔAC * ((L0 + nr key * ρ : Nat) : Time) +
    2 * r.1.ΔAC
  have hlen : ∀ key, 0 ≤ len key := fun key =>
    add_nonneg (mul_nonneg (by linarith only [hΔ]) (Nat.cast_nonneg _)) (by linarith only [hΔ])
  have hrest' : ∀ y i, r.2.point.HonestAt y (evtTime r i) → IsCall r y i → evtTime r i ≤ T →
      ∀ w, lastRestart r y i = some w → w ≤ max g 0 := by
    intro y i hy hi hiz w hw
    obtain ⟨j, hj, hres, rfl⟩ := lastRestart_spec hw
    have hji : evtTime r j ≤ evtTime r i := laws.cutTime_mono (j + 1) (i + 1) (by omega) hi.1
    exact hrest y j (fun hf => hy (r.2.faultyAt_mono hji hf)) hres (hji.trans hiz)
  have hsum : S.ready K g r + ∑ j ∈ Finset.range 4, (len (2 * base + j) + r.1.ΔAC) < T := by
    have h0 : nr (2 * base + 0) = 2 := by simp [nr]
    have h1 : nr (2 * base + 1) = 1 := by simp [nr]
    have h2 : nr (2 * base + 2) = 1 := by simp [nr]
    have h3' : nr (2 * base + 3) = 0 := by simp [nr]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, len, h0, h1, h2, h3']
    have hρ : (6 : Time) ≤ ρ := by
      have : 6 ≤ ρ := by simp only [ρ]; omega
      exact_mod_cast this
    have hcoef : (resetCoeff ep X : Time) =
        16 * (2 * (ep.k : Time) + (X : Nat)) + 24 * ((ep.timeout : Time) + (X : Nat)) + 40 := by
      unfold resetCoeff; push_cast; ring
    have hρd : (ρ : Time) = (ep.timeout : Time) + (X : Nat) := by simp only [ρ]; push_cast; ring
    rw [hT, hcoef]
    simp only [L0]
    push_cast
    rw [hρd] at hρ ⊢
    nlinarith only [hΔ1, mul_le_mul_of_nonneg_right hρ hΔ.le]
  have hrz : max g 0 + 2 * r.1.ΔAC ≤ S.ready K g r := by linarith only [hready, hΔ]
  have hrc : resetCut r g + r.1.ΔAC ≤ S.ready K g r := by linarith only [hready, hcut2, hΔ]
  obtain ⟨key, hk1, hk2, a, ha, hak, J, hW⟩ := exists_frameWindow_of_no_reset hclean hfault
    hnet hcatch hcut hczh hn hrz hrc hrest' len hlen hsum
  have hpart : ∑ j ∈ Finset.range (key - 2 * base + 1), (len (2 * base + j) + r.1.ΔAC) ≤
      ∑ j ∈ Finset.range 4, (len (2 * base + j) + r.1.ΔAC) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun j _ _ => add_nonneg (hlen _) hΔ.le)
  have hhiT : a + len key < T := by linarith only [hak, hpart, hsum]
  -- the first slot of the window
  have ha0 : 0 ≤ a := by linarith only [ha, hready, le_max_right g 0, hΔ]
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith only [hΔ]
  have hq : 0 ≤ a / (4 * r.1.ΔAC) := Int.ediv_nonneg ha0 hL.le
  have hmod := Int.emod_lt_of_pos a hL
  have hmod₀ := Int.emod_nonneg a hL.ne'
  have hdiv := Int.emod_add_mul_ediv a (4 * r.1.ΔAC)
  set s₀ := (a / (4 * r.1.ΔAC)).toNat + 1 with hs₀
  have hs₀a : a < slotStart r s₀ ∧ slotStart r s₀ ≤ a + 4 * r.1.ΔAC := by
    change a < 4 * r.1.ΔAC * (((a / (4 * r.1.ΔAC)).toNat + 1 : Nat) : Time) ∧
      4 * r.1.ΔAC * (((a / (4 * r.1.ΔAC)).toNat + 1 : Nat) : Time) ≤ a + 4 * r.1.ΔAC
    push_cast
    rw [Int.toNat_of_nonneg hq]
    constructor <;> nlinarith only [hmod, hmod₀, hdiv]
  have hbud : slotStart r (s₀ + 2 * ep.k + X + nr key * (ep.timeout + X) + 1) +
      2 * r.1.ΔAC ≤ a + len key := by
    have he : slotStart r (s₀ + 2 * ep.k + X + nr key * (ep.timeout + X) + 1) =
        slotStart r s₀ + 4 * r.1.ΔAC * ((2 * ep.k + X + nr key * (ep.timeout + X) + 1 : Nat) :
          Time) := by
      simp only [slotStart]; push_cast; ring
    rw [he]
    simp only [len, L0, ρ]
    push_cast
    nlinarith only [hs₀a.2]
  obtain ⟨y, j, att, hy, hs, hlt, hj⟩ := rise_signs hrun hnet hrest hTz (by omega) (by omega)
    (hph r hclean) (hrf r g T hrun hnet hcatch hTz) hc hp hW
    (by linarith only [ha, hready, hΔ])
    (by
      have hr0 : 0 ≤ S.ready K g r := by linarith only [hready, le_max_right g 0, hΔ]
      rw [max_eq_left hr0]
      linarith only [ha, hΔ])
    (by linarith only [hhiT, hTh])
    hhiT.le (n := nr key) (H := base) hs₀a.1.le hbud
    (by intro ht; simp only [nr]; split_ifs <;> omega)
    (by intro ht; simp only [nr]; split_ifs <;> omega)
  have hjT : evtTime r j ≤ T := hj.trans hhiT.le
  exact ⟨y, j, att, fun hf => hy (r.2.faultyAt_mono (max_le hczh (hjT.trans hTz)) hf), hs, hlt,
    hjT⟩

/-- **The drain budget from D2's suppliers and service.** `ResetHealBudgetSupply` from the
`proposal_height` and `report_follow` fields of `ACHealing` and network service through the
horizon. -/
theorem resetHealBudgetSupply_of_rise
    (hph : ∀ (r : (epbsSystem ep V).Run), CleanRun r → ∀ lo hi M top J,
      FrameWindow r lo hi M top J → ∀ i B, Proposed ep r i B →
      lo ≤ evtTime r i → evtTime r i ≤ hi →
      let y := r.2.key B.proposer
      r.2.point.HonestAt y (evtTime r i) →
      (r.2.point.faultyAt (evtTime r i)).card <
        2 * (Family.params (Reads.atCut r y i)).toParams.fg.q - Fintype.card V →
      ∃ p e o, (eventLog r y i)[p]? = some e ∧
        e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) ∧
        let pre := fgBeforeCall r y i p
        let post := fgBeforeCall r y i (p + 1)
        pre.hmax - 1 ≤ (post.σ B.root).h ∧ pre.hj < (post.σ B.root).h)
    (hrf : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
        Goldilocks.Anc (HonestBlocks r) B R ∧
        ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
        ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
          e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
        slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
        ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
          Goldilocks.Anc (HonestBlocks r) R D)
    (hservice : ∀ (r : (epbsSystem ep V).Run) g z, HealthyRun r g → z ≤ r.2.horizon →
      NetService r g z ∧ CatchRun r g (2 * r.1.ΔAC) ∧
        ∀ y i, r.2.point.HonestAt y (evtTime r i) → RestartAt r y i → evtTime r i ≤ z →
          evtTime r i ≤ max g 0) :
    ResetHealBudgetSupply ep V :=
  resetHealBudgetSupply_of_observed_reset (reset_within_of_rise hph hrf hservice) hservice

end Consensus.EpbsGoldilocks

end
