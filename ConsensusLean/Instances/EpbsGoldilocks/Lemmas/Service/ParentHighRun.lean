module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SharedViable
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerStatusLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.OlderHeadRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The parent of a post-drain honest proposal is high

In an admissible run drained at `u`, the honest parent `R` of an honest proposal `B` of a slot
after `u` lies above the target block `X` of the reset's high joint lock `l`
(`highSeed_of_drained_held`): `l`'s target refines `⟨B, PENDING⟩`
(`runExtends_proposal_of_highLock` with the seat witness `seatTarget_above_F`), and `X` is of slot
at most `l.slot < B.slot`, so `X ≠ B`. `X` is held above the reset height, so `R` is above it in
every store holding `R` (`parent_highAnchor_of_drained`, `proposalParentHigh_of_drained`).

The proposal itself is high (`highAt_proposal_of_drained`). So a fast lock on `⟨B, PENDING⟩` of
slot `B.slot` is a high joint lock, carried by every later honest ballot cast by `z`
(`highCarry_at`); its target being PENDING, those ballots extend `⟨B, PENDING⟩`
(`nextBallotsAbove_of_lock`). -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A post-drain honest proposal has a high honest strict ancestor**: the target block of the
reset's high joint lock. -/
theorem seed_below_proposal_of_drained [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hu : u ≤ B.slot) (hz : slotStart r B.slot ≤ z) :
    ∃ X ∈ HonestBlocks r, HighAt r (resetHeight r g) X.root ∧
      Goldilocks.Anc (HonestBlocks r) X B ∧ X ≠ B := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hsubH := honestBlocks_subset_held (r := r)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono hsubH
  have hdr : drainTime ep r aR ≤ u := hD.2.2.2.2.1
  unfold drainTime at hdr
  have hk2 := ep.two_le_k
  obtain ⟨s, hs⟩ : ∃ s, B.slot = s + 1 := ⟨B.slot - 1, by omega⟩
  -- drained at the proposal's slot
  have hD' : DrainedAt ep r g aR B.slot z := by
    refine ⟨hD.1, hD.2.1.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show u ≤ B.slot by omega)) (by linarith)) _), hD.2.2.1, hD.2.2.2.1,
      hD.2.2.2.2.1.trans (by omega), hD.2.2.2.2.2⟩
  -- the proposal's event, its proposer honest there
  set y := r.2.key B.proposer
  have hti : evtTime r i = 4 * r.1.ΔAC * B.slot := proposed_evtTime hB.1
  have hzi : evtTime r i ≤ z := hti ▸ hz
  have hcall : IsCall r y i := Family.tick_isCall hv hB.1.1
  have hil : i < r.2.events.length := hcall.1
  have hyt : evtTime r i ≤ slotStart r B.slot + r.1.ΔAC := by
    change evtTime r i ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC
    linarith
  have hy : r.2.point.HonestAt y (evtTime r i) := fun hf =>
    hB.2 (r.2.point.faultyAt_mono hyt hf)
  have hcut : HonestCut r y i := ⟨hil.le, fun hf => hy (r.2.point.faultyAt_mono
    (cutTime_le hv (Nat.le_succ i) hil) hf)⟩
  have hCH : B ∈ HonestBlocks r :=
    honestBlocks_of_proposal_held hv hB (proposal_held_after hv hnc hB (by omega))
  -- the reset's high joint lock
  have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1
    (g_le_floor g (4 * r.1.ΔAC) (by positivity))
  obtain ⟨l, n, hl, hn, hnz, hla, -⟩ := highSeed_of_drained_held hv hnc hD hF3
  -- the proposal is not the first event: the reset's signature comes before it
  obtain ⟨j, hij⟩ : ∃ j, i = j + 1 := by
    refine ⟨i - 1, ?_⟩
    obtain ⟨-, k₀, -, -, ⟨-, hk₀, -⟩, -, hka⟩ := hD.2.2.2.1.2.1.1
    by_contra hne
    have hi0 : i = 0 := by omega
    have hle : evtTime r i ≤ evtTime r k₀ :=
      cutTime_le hv (by omega) (Nat.succ_le_of_lt hk₀)
    have hd : (0 : Int) < 4 * r.1.ΔAC := by positivity
    have h0 : 0 ≤ aR := hka ▸ evtTime_nonneg hv k₀
    have h1 := Int.lt_ediv_add_one_mul_self aR hd
    have h2 := Int.toNat_of_nonneg (Int.ediv_nonneg h0 hd.le)
    have h3 : ((aR / (4 * r.1.ΔAC)).toNat + 1 : Int) ≤ (B.slot : Int) := by
      exact_mod_cast (show (aR / (4 * r.1.ΔAC)).toNat + 1 ≤ B.slot by omega)
    rw [h2] at h3
    rw [hti, hka] at hle
    nlinarith
  -- `l`'s target refines the proposal
  have hext := runExtends_proposal_of_highLock hv hnc hD' hAdm hB.1 hs hij hCH hcut hy hzi
    (seatTarget_above_F hv hnc hD' hB.1 hs hy hzi) hl hn hnz (by omega)
  obtain ⟨w, kw, hkw, hw, X, hXw, hXr, hXh⟩ := highAt_iff.mp (highLock_iff.mp hl).2
  have hXH : X ∈ HonestBlocks r := store_subset_honestBlocks hv hkw hw hXw
  have anc {x y : Node} {Y : Beacon (Fintype.card V)} (hY : Y ∈ HonestBlocks r)
      (hyr : Y.root = x.root) (h : RunExtends r x y) :
      ∃ T ∈ HonestBlocks r, T.root = y.root ∧ Goldilocks.Anc (HonestBlocks r) Y T := by
    obtain ⟨B0, -, hE⟩ := runExtends_iff.mp h
    have hxe : x = ⟨Y.root, x.status⟩ := by
      cases x; simp only [Node.mk.injEq, and_true]; exact hyr.symm
    rw [hxe] at hE
    exact anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hY hE
  obtain ⟨T, hT, hTr, hXT⟩ := anc hXH hXr hext
  obtain rfl : T = B := hinj hT hCH hTr
  -- `X` is of slot at most `l.slot`, below the target block of `l`'s counted ballot
  obtain ⟨-, c, jc, -, hc, hcs, hcext, -, -⟩ :=
    refinedCountedBefore_of_run_horizon hv hF3 l n (highLock_iff.mp hl).1
  obtain ⟨Tc, hTc, hTcr, hXTc⟩ := anc hXH hXr hcext
  have hTcs := (honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) c jc hc Tc hTc hTcr).1
  have hXs : X.slot ≤ l.slot :=
    ((hXTc.mono hsubH).slot_le hcoh).1.trans (hcs ▸ hTcs)
  have hne : X ≠ T := fun h => by rw [h] at hXs; omega
  exact ⟨X, hXH, highAt_iff.mpr ⟨w, kw, hkw, hw, X, hXw, rfl, hXh⟩, hXT, hne⟩

/-- **The honest parent of a post-drain honest proposal has a high honest ancestor**: the target
block of the reset's high joint lock (`seed_below_proposal_of_drained`). -/
theorem parent_highAnchor_of_drained [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hu : u ≤ B.slot) (hz : slotStart r B.slot ≤ z)
    {R : Beacon (Fintype.card V)} (hR : R ∈ HonestBlocks r) (hpar : B.parent = some R.root) :
    ∃ X ∈ HonestBlocks r, HighAt r (resetHeight r g) X.root ∧
      Goldilocks.Anc (HonestBlocks r) X R := by
  obtain ⟨X, hXH, hXh, hXB, hne⟩ := seed_below_proposal_of_drained hv hnc hD hAdm hB hu hz
  refine ⟨X, hXH, hXh, ?_⟩
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  rcases Relation.ReflTransGen.cases_tail hXB with h | ⟨P, hXP, hP, -, hPar⟩
  · exact (hne h.symm).elim
  obtain rfl : P = R := hinj hP hR (Option.some.inj (hPar.symm.trans hpar))
  exact hXP

/-- **A block above a high honest block is high in every store holding it**: chain states agree
across stores (all within the coherent held blocks), and heights grow along ancestry. -/
theorem height_lt_of_highAnchor (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {H : Nat} {X R : Beacon (Fintype.card V)}
    (hXH : X ∈ HonestBlocks r) (hXh : HighAt r H X.root)
    (hXR : Goldilocks.Anc (HonestBlocks r) X R) {v : V} {k : Nat}
    (hRk : R ∈ (Reads.atCut r v k).node.fg.tree) :
    H < ((Reads.atCut r v k).node.fg.σ R.root).h := by
  have hcoh := heldBlocks_coherent hv hnc
  have held (x : V) (m : Nat) : (Reads.atCut r x m).node.fg.tree ⊆
      FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨x, m, h⟩
  obtain ⟨x, m, -, -, Y, hY, hYr, hYh⟩ := highAt_iff.mp hXh
  obtain rfl : Y = X := hcoh.1 (held x m hY) (honestBlocks_subset_held hXH) hYr
  have hrU := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v k)).1
  have hrX := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x m)).1
  have hXRU := ProtocolBlocks.anc_of_anc_universe hrU hcoh (held v k)
    (hXR.mono honestBlocks_subset_held) hRk
  have hXU : Y ∈ (Reads.atCut r v k).node.fg.tree := by
    rcases Relation.ReflTransGen.cases_head hXRU with h | ⟨Z, hYZ, -⟩
    · exact h ▸ hRk
    · exact hYZ.1
  have hσ := ProtocolBlocks.σ_eq_of_mem hrX hrU hcoh.1 (held x m) (held v k) hY hXU
  have hle := Goldilocks.Healing.h_le_of_store_anc hrU hXRU
  rw [hσ] at hYh
  omega

/-- **A post-drain honest proposal is high**: held by its proposer after the proposal event, above
the reset's high seed (`seed_below_proposal_of_drained`, `height_lt_of_highAnchor`). -/
theorem highAt_proposal_of_drained [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hu : u ≤ B.slot) (hz : slotStart r B.slot ≤ z) :
    HighAt r (resetHeight r g) B.root := by
  obtain ⟨X, hXH, hXh, hXB, -⟩ := seed_below_proposal_of_drained hv hnc hD hAdm hB hu hz
  have hdr : drainTime ep r aR ≤ u := hD.2.2.2.2.1
  unfold drainTime at hdr
  have hheld := proposal_held_after hv hnc hB (by omega)
  have hil : i < r.2.events.length := (Family.tick_isCall hv hB.1.1).1
  have hti : evtTime r i = slotStart r B.slot := proposed_evtTime hB.1
  have hy : r.2.point.HonestAt (r.2.key B.proposer) (r.2.cutTime (i + 1)) := fun hf =>
    hB.2 (r.2.point.faultyAt_mono (show evtTime r i ≤ _ by rw [hti]; linarith [r.1.ΔAC_pos]) hf)
  exact highAt_iff.mpr ⟨_, i + 1, Nat.succ_le_of_lt hil, hy, B, hheld, rfl,
    height_lt_of_highAnchor hv hnc hXH hXh hXB hheld⟩

/-- **`ProposalParentHigh` in an admissible drained run.** The high honest ancestor of the
parent (`parent_highAnchor_of_drained`) is held above the reset height; chain states agree across
stores, and heights grow along ancestry, so the parent is above the reset height in every store
holding it. -/
theorem proposalParentHigh_of_drained [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) : ProposalParentHigh r g u z := by
  refine proposalParentHigh_iff.mpr fun i B hB hu hz R hR hpar v k hRk => ?_
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨X, hXH, hXh, hXR⟩ :=
    parent_highAnchor_of_drained hv hnc hD hAdm hB (by omega) (by linarith) hR hpar
  exact height_lt_of_highAnchor hv hnc hXH hXh hXR hRk

/-- **The honest ballots after a post-drain honest proposal extend it, given a fast lock on it.**
`lock` is an honest fast lock on `⟨C, PENDING⟩` of slot `C.slot`, held at a cut by `z` (the
regular close of `C`'s slot installs one under HEAD unanimity). `C` is high
(`highAt_proposal_of_drained`), so the lock is a high joint lock of floor `slot(g) + 3`, and
`highCarry_at` puts every honest ballot of a later slot cast by `z` above `C`. -/
theorem nextBallotsAbove_of_lock [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : HonestProposal r i C) (hu : u ≤ C.slot)
    (lock : ∃ l n, HonestFastLock r C.slot l n ∧ l.slot = C.slot ∧
      l.target = ⟨C.root, .pending⟩ ∧ r.2.cutTime n ≤ z)
    {s : Nat} (hs : C.slot < s) (hsz : slotStart r s + r.1.ΔAC ≤ z) :
    NextBallotsAbove r C.root s := by
  refine nextBallotsAbove_iff.mpr fun c jc hc _ _ hcs => ?_
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
  obtain ⟨l, n, hl, hls, hlt, hnz⟩ := lock
  obtain ⟨hn, v, hvn, hll, hf, -⟩ := honestFastLock_iff.mp hl
  -- the floor `slot(g) + 3` is below `C.slot`
  have hgs : (g / (4 * r.1.ΔAC)).toNat ≤ ((max g 0) / (4 * r.1.ΔAC)).toNat :=
    Int.toNat_le_toNat (Int.ediv_le_ediv hL (le_max_left g 0))
  have hσ := gstSlot_add_le_of_drained hD
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1
    (g_le_floor g (4 * r.1.ΔAC) hL)
  have hCz : slotStart r C.slot ≤ z := by
    have : slotStart r C.slot ≤ slotStart r s :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hs.le) hL.le
    linarith
  have hHigh : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n :=
    highLock_iff.mpr ⟨jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr
      ⟨hn, v, hvn, hll, hf, by omega⟩)),
      hlt ▸ highAt_proposal_of_drained hv hnc hD hAdm hC hu hCz⟩
  have hcz : r.2.cutTime (jc + 1) ≤ z := by
    have h := (emittedAt_time hv hc).2
    rw [hcs] at h
    change r.2.cutTime (jc + 1) ≤ slotStart r s + r.1.ΔAC at h
    linarith
  have hab := highCarry_at hv hnc hD hF (by omega) le_rfl l n hHigh hn hnz c jc hc hcz
    (by omega)
  obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp hab
  have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT c.target.status
  rw [hRr, hlt] at h
  have hct : c.target = ⟨T.root, c.target.status⟩ := by
    cases hc' : c.target; rw [hc'] at hTr; simp only [Node.mk.injEq, and_true]; exact hTr.symm
  rw [hct]
  exact h

/-- **The honest ballots after a unanimous post-drain proposal extend it.** In an admissible run
drained at `u`, for an honest proposal `C` with `u ≤ C.slot` whose slot's honest HEADs all target
`⟨C, PENDING⟩` (`HeadsTargetProposal`), every horizon-honest seat's HEAD of a later slot `s` with
`ts(s) + 2Δ ≤ z` extends `⟨C, PENDING⟩`. The named inputs are the proposal on the next casters'
lines (`NextCastLine`) and on the close readers' lines (`CloseLine`), and a reader ready at `C`'s
regular close `ts(C.slot) + 6Δ`. The close installs the fast lock on `⟨C, PENDING⟩`
(`final_anchor_regular_lock_of_emitted`, with the reader's locks comparable by
`closeStoredLocks_of_lines`), read at the close's end cut (`regularCall_at_endCut`); then
`nextBallotsAbove_of_lock`. -/
theorem nextBallotsAbove_of_drained [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : HonestProposal r i C) (hu : u ≤ C.slot) (heads : HeadsTargetProposal r C)
    (castLine : NextCastLine r C) (closeLine : CloseLine r C)
    (ready : ∃ y, ReadyRead ep r y (slotStart r C.slot + 6 * r.1.ΔAC))
    {s : Nat} (hs : C.slot < s) (hsz : slotStart r s + 2 * r.1.ΔAC ≤ z) :
    NextBallotsAbove r C.root s := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hh : HealthyRun r g := ⟨⟨hv, hnc⟩, ⟨avail, hAdm⟩, hD.2.2.1⟩
  have hnet : NetService r g z := hD.2.2.2.1.1
  have hzH : z ≤ r.2.horizon := hD.2.2.2.2.2
  have hk2 := ep.two_le_k
  have hgk := gstSlot_add_le_of_drained hD
  have hpos : 0 < C.slot := by omega
  have hmono {a b : Nat} (hab : a ≤ b) : slotStart r a ≤ slotStart r b :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hab) (by linarith only [hΔ])
  have hstep : slotStart r (C.slot + 1) = slotStart r C.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hprev : slotStart r C.slot = slotStart r (C.slot - 1) + 4 * r.1.ΔAC := by
    conv_lhs => rw [show C.slot = (C.slot - 1) + 1 by omega]
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hg' : g ≤ slotStart r (C.slot - 1) :=
    (gst_le_of_drained hD).trans (hmono (by omega))
  have h0 : (0 : Time) ≤ slotStart r (C.slot - 1) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
  have hGST : max g 0 ≤ slotStart r C.slot :=
    max_le (by linarith only [hg', hprev, hΔ]) (by linarith only [h0, hprev, hΔ])
  have hclose : slotStart r (C.slot + 1) + 2 * r.1.ΔAC ≤ z := by
    linarith only [hmono (show C.slot + 1 ≤ s by omega), hsz]
  have h6 : slotStart r (C.slot + 1) + 2 * r.1.ΔAC = slotStart r C.slot + 6 * r.1.ΔAC := by
    rw [hstep]; linarith only []
  have hlocks := closeStoredLocks_of_lines hh hnet hzH hC hpos hg' hclose heads castLine
    closeLine
  -- the close's fast lock, read at the close's end cut
  obtain ⟨y, hready⟩ := ready
  obtain ⟨j, e, ℓ, hj, he, -, -, -, -, hev, -, -, -, hl, -⟩ :=
    regularCall_at_endCut hv hready (fun j => (batch_regularPhase (r := r) y j C.slot).2)
  have htick : r.2.events[j]? = some (.tick y (slotStart r (C.slot + 1) + 2 * r.1.ΔAC)) := by
    rw [h6]; exact hev
  have hyt : r.2.point.HonestAt y (slotStart r C.slot + 6 * r.1.ΔAC) := hready.2.2.1
  have hy : r.2.point.HonestAt y (evtTime r j) := hj ▸ hyt
  have hy' : r.2.point.HonestAt y (slotStart r (C.slot + 1) + 2 * r.1.ΔAC) := h6 ▸ hyt
  have hgen : C.root ≠ ep.genesisRoot := by
    obtain ⟨-, o, -, item, -, -, hCi⟩ := hC.1
    rw [hCi]
    change Wire.taggedRoot ep.genesisRoot (r.2.hash item) ≠ _
    unfold Wire.taggedRoot
    split <;> omega
  obtain ⟨hmem, hpost⟩ := closeLine_iff.mp closeLine y j htick hy'
  obtain ⟨e', expiry, he', hle, -⟩ := final_anchor_regular_lock_of_emitted hh hnet hzH hpos hg'
    hGST (by linarith only [hclose, hstep, hΔ]) htick hy hgen hmem hpost
    (headsTargetProposal_iff.mp heads) (closeStoredLocks_iff.mp hlocks y j htick hy')
  obtain rfl : e' = e := Option.some.inj (he'.symm.trans he)
  have h6pos : (0 : Time) ≤ slotStart r C.slot + 6 * r.1.ΔAC := by
    linarith only [h0, hprev, hΔ]
  have hl' := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  set n := ((epbsSystem ep V).trace r).endCut (slotStart r C.slot + 6 * r.1.ΔAC)
  have hnt : r.2.cutTime n ≤ slotStart r C.slot + 6 * r.1.ΔAC :=
    Nat.findGreatest_spec (P := fun i => ((epbsSystem ep V).trace r).cutTime i ≤ _)
      (Nat.zero_le _) (by rw [hl'.cutTime_zero]; exact h6pos)
  have hcut : n ≤ r.2.events.length ∧ r.2.point.HonestAt y (r.2.cutTime n) :=
    ⟨Nat.findGreatest_le _, fun hf => hyt (r.2.faultyAt_mono hnt hf)⟩
  refine nextBallotsAbove_of_lock hv hnc hD hAdm hC hu
    ⟨_, _, honestFastLock_iff.mpr ⟨hcut.1, y, hcut.2, hl ▸ hle, rfl, le_rfl⟩, rfl, rfl,
      hnt.trans (by linarith only [hclose, h6])⟩ hs
    (by linarith only [hsz, hΔ])

/-- **HEAD unanimity at `C`'s slot puts the slot's honest HEADs above `C`** (`SlotBallotsAbove`,
the form `NextBallotsAbove r C.root C.slot`). -/
theorem slotBallotsAbove_of_heads (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : HonestProposal r i C) (hpos : 0 < C.slot) (heads : HeadsTargetProposal r C) :
    NextBallotsAbove r C.root C.slot :=
  nextBallotsAbove_iff.mpr fun c jc hc _ _ hcs => by
    rw [headsTargetProposal_iff.mp heads c jc hc hcs]
    exact ⟨C, honestProposal_mem_honestBlocks hv hnc hC hpos, .refl⟩

/-- A ballot extending `⟨C, PENDING⟩` is above `C`'s root. -/
private theorem ballotAbove_of_runExtends_pending (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {C : Beacon (Fintype.card V)} (hC : C ∈ HonestBlocks r)
    {c : HeadVote (Fintype.card V)} (h : RunExtends r ⟨C.root, .pending⟩ c.target) :
    BallotAbove r C.root c := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨B0, -, hE⟩ := runExtends_iff.mp h
  obtain ⟨T, hT, hTr, hCT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hC hE
  exact ballotAbove_iff.mpr ⟨C, hC, rfl, T, hT, hTr, hCT⟩

/-- **The high joint locks up to `C`'s slot are on `C`'s line, given `SlotBallotsAbove`.** In a
drained run, for an honest proposal `C` with `u ≤ C.slot` whose slot's horizon-honest HEADs extend
`⟨C, PENDING⟩`: an older high lock is carried by such a HEAD (`highCarry_at`), and a lock of
`C`'s slot has one as its counted ballot, so its target and `C` lie below a common ballot. -/
theorem highLock_rootsComparable_of_slotBallots [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : HonestProposal r i C) (hu : u ≤ C.slot)
    (hCz : slotStart r C.slot + 3 * r.1.ΔAC ≤ z) (hsb : NextBallotsAbove r C.root C.slot)
    {l : Lock} {n : Nat} (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z) (hls : l.slot ≤ C.slot) :
    RootsComparable r l.target.root C.root := by
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
  have hcoh := heldBlocks_coherent hv hnc
  have hk2 := ep.two_le_k
  have hgk := gstSlot_add_le_of_drained hD
  have hpos : 0 < C.slot := by omega
  have hCH := honestProposal_mem_honestBlocks hv hnc hC hpos
  have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_floor g (4 * r.1.ΔAC) hL)
  have hgs : (g / (4 * r.1.ΔAC)).toNat ≤ ((max g 0) / (4 * r.1.ΔAC)).toNat :=
    Int.toNat_le_toNat (Int.ediv_le_ediv hL (le_max_left g 0))
  have hσl := jointLock_slot_ge (highLock_iff.mp hl).1
  have above {c : HeadVote (Fintype.card V)} {jc : Nat} (hc : EmittedAt r c jc)
      (hh : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon)
      (hseat : c.signer ∈ r.2.sel (.c1 C.slot)) (hcs : c.slot = C.slot) :
      BallotAbove r C.root c :=
    ballotAbove_of_runExtends_pending hv hnc hCH (nextBallotsAbove_iff.mp hsb c jc hc hh hseat hcs)
  rcases Nat.lt_or_ge l.slot C.slot with hlt | hge
  · -- an honest HEAD of `C`'s slot carries the older lock
    have hFC : CommitteeHonestHalf r C.slot := hF3.mono (by omega)
    have hcard : (r.2.sel (.c1 C.slot)).card = min (Fintype.card V) ep.headSeats := by
      have h := (show r.2.ExecutionValid from hv).selValid (.c1 C.slot)
      change (r.2.sel (.c1 C.slot)).card = min ep.headSeats (Fintype.card V) at h
      rw [h, min_comm]
    have hCh : 4 * r.1.ΔAC * C.slot ≤ r.2.horizon := by
      change slotStart r C.slot ≤ _; linarith only [hCz, hD.2.2.2.2.2, hΔ]
    have hhalf := (committeeHonestHalf_iff.mp hFC) C.slot le_rfl hCh
    obtain ⟨k, hk, hkh⟩ : ∃ k ∈ r.2.sel (.c1 C.slot),
        r.2.point.HonestAt (r.2.key k) r.2.horizon := by
      by_contra hall
      push Not at hall
      have hsub : r.2.sel (.c1 C.slot) ⊆ (r.2.sel (.c1 C.slot)).filter
          (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon) :=
        fun k hk => Finset.mem_filter.mpr ⟨hk, hall k hk⟩
      have := Finset.card_le_card hsub
      have hpos' : 0 < min (Fintype.card V) ep.headSeats :=
        lt_min Fintype.card_pos ep.headSeats_pos
      omega
    have hg1 : g ≤ 4 * r.1.ΔAC * ((C.slot - 1 : Nat) : Int) :=
      (gst_le_of_drained hD).trans (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (show u - ep.k ≤ C.slot - 1 by omega)) hL.le)
    obtain ⟨c, jc, hc, hck, hcs⟩ := honest_seat_casts hv hD.2.2.2.2.2 hD.2.2.1.2.1.2 C.slot hpos
      hg1 (by change slotStart r C.slot + 3 * r.1.ΔAC ≤ z; exact hCz) k hk hkh
    have hcz : r.2.cutTime (jc + 1) ≤ z := by
      have h := (emittedAt_time hv hc).2
      rw [hcs] at h
      change r.2.cutTime (jc + 1) ≤ slotStart r C.slot + r.1.ΔAC at h
      linarith
    have hab := highCarry_at hv hnc hD hF3 (by omega) le_rfl l n hl hn hnz c jc hc hcz
      (by omega)
    exact rootsComparable_of_common_ballot hcoh hab (above hc (hck ▸ hkh) (hck ▸ hk) hcs)
  · -- the lock of `C`'s slot has an honest counted HEAD of that slot
    obtain ⟨⟨R, hR, hRr⟩, c, jc, -, hc, hcs, hext, hch, hcseat⟩ :=
      refinedCountedBefore_of_run_horizon hv hF3 l n (highLock_iff.mp hl).1
    have hls' : l.slot = C.slot := by omega
    have hab : BallotAbove r l.target.root c := by
      obtain ⟨B0, -, hE⟩ := runExtends_iff.mp hext
      have hxe : l.target = ⟨R.root, l.target.status⟩ := by
        cases hlt : l.target; rw [hlt] at hRr; simp only [Node.mk.injEq, and_true]
        exact hRr.symm
      rw [hxe] at hE
      obtain ⟨T, hT, hTr, hRT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩)
        ((heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held) hR hE
      exact ballotAbove_iff.mpr ⟨R, hR, hRr, T, hT, hTr, hRT⟩
    exact rootsComparable_of_common_ballot hcoh hab
      (above hc hch (hls' ▸ hcs ▸ hcseat) (hcs.trans hls'))

end Consensus.EpbsGoldilocks

end
