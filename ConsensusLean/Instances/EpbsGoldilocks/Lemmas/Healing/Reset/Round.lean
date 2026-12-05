module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Rise
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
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

end Consensus.EpbsGoldilocks

end
