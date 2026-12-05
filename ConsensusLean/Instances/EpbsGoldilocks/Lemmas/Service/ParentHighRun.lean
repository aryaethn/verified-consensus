module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SharedViable
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerStatusLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.OlderHeadRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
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

end Consensus.EpbsGoldilocks

end
