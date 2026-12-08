module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SharedViable
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerStatusLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.OlderHeadRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.FinalitySlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalParent
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.AfterReset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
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

/-- **The proposal-level setup of a post-drain honest proposal**: its slot is a successor, its
event is a successor, the run is drained at its slot, it is an honest block, and its proposer is
honest at its event, which is by `z`. -/
theorem proposal_setup_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hu : u ≤ B.slot) (hz : slotStart r B.slot ≤ z) :
    ∃ s j, B.slot = s + 1 ∧ i = j + 1 ∧ DrainedAt ep r g aR B.slot z ∧ B ∈ HonestBlocks r ∧
      HonestCut r (r.2.key B.proposer) i ∧
      r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) ∧ evtTime r i ≤ z := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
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
  exact ⟨s, j, hs, hij, hD', hCH, hcut, hy, hzi⟩

/-- **A high joint lock two or more slots older than a post-drain honest proposal refines it**
(`runExtends_proposal_of_highLock` at the proposal, drained at its slot, with the seat witness
`seatTarget_above_F`): for a high joint lock `l` of a cut by `z` with `l.slot + 2 ≤ B.slot`, `l`'s
target refines `⟨B, PENDING⟩`. -/
theorem runExtends_proposal_of_drained [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hu : u ≤ B.slot) (hz : slotStart r B.slot ≤ z)
    {l : Lock} {n : Nat} (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z) (h2 : l.slot + 2 ≤ B.slot) :
    RunExtends r l.target ⟨B.root, .pending⟩ := by
  obtain ⟨s, j, hs, hij, hD', hCH, hcut, hy, hzi⟩ := proposal_setup_of_drained hv hnc hD hB hu hz
  exact runExtends_proposal_of_highLock hv hnc hD' hAdm hB.1 hs hij hCH hcut hy hzi
    (seatTarget_above_F hv hnc hD' hB.1 hs hy hzi) hl hn hnz h2

/-- **A post-drain honest proposal has a high honest strict ancestor**: the target block of the
reset's high joint lock. -/
theorem seed_below_proposal_of_drained [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {i : Nat} {B : Beacon (Fintype.card V)}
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
  have hCH : B ∈ HonestBlocks r :=
    honestBlocks_of_proposal_held hv hB (proposal_held_after hv hnc hB (by omega))
  -- the reset's high joint lock
  have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1
    (g_le_floor g (4 * r.1.ΔAC) (by positivity))
  obtain ⟨l, n, hl, hn, hnz, hla, -⟩ := highSeed_of_drained_held hv hnc hD hF3
  -- `l`'s target refines the proposal
  have hext := runExtends_proposal_of_drained hv hnc hD hAdm hB hu hz hl hn hnz (by omega)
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
    (hAdm : Relayed r avail) {i : Nat} {B : Beacon (Fintype.card V)}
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
    (hAdm : Relayed r avail) {i : Nat} {B : Beacon (Fintype.card V)}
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
    (hAdm : Relayed r avail) : ProposalParentHigh r g u z := by
  refine proposalParentHigh_iff.mpr fun i B hB hu hz R hR hpar v k hRk => ?_
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨X, hXH, hXh, hXR⟩ :=
    parent_highAnchor_of_drained hv hnc hD hAdm hB (by omega) (by linarith) hR hpar
  exact height_lt_of_highAnchor hv hnc hXH hXh hXR hRk

/-- **Every honest ballot after a post-drain honest proposal extends it, given a fast lock on it.**
`lock` is an honest fast lock on `⟨C, PENDING⟩` of slot `C.slot`, held at a cut by `z` (the
regular close of `C`'s slot installs one under HEAD unanimity). `C` is high
(`highAt_proposal_of_drained`), so the lock is a high joint lock of floor `slot(g) + 3`, and
`highCarry_at` puts every honest ballot of a later slot cast by `z` above `C`. -/
theorem runExtends_of_proposalLock [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : HonestProposal r i C) (hu : u ≤ C.slot)
    (lock : ∃ l n, HonestFastLock r C.slot l n ∧ l.slot = C.slot ∧
      l.target = ⟨C.root, .pending⟩ ∧ r.2.cutTime n ≤ z)
    {c : HeadVote (Fintype.card V)} {jc : Nat} (hc : EmittedAt r c jc)
    (hcz : r.2.cutTime (jc + 1) ≤ z) (hcs : C.slot < c.slot) :
    RunExtends r ⟨C.root, .pending⟩ c.target := by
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
    have h1 := (emittedAt_time hv hc).1
    have : slotStart r C.slot ≤ 4 * r.1.ΔAC * c.slot :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hcs.le) hL.le
    linarith
  have hHigh : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n :=
    highLock_iff.mpr ⟨jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr
      ⟨hn, v, hvn, hll, hf, by omega⟩)),
      hlt ▸ highAt_proposal_of_drained hv hnc hD hAdm hC hu hCz⟩
  have hab := highCarry_at hv hnc hD hF (by omega) le_rfl l n hHigh hn hnz c jc hc hcz
    (by omega)
  obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp hab
  have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT c.target.status
  rw [hRr, hlt] at h
  have hct : c.target = ⟨T.root, c.target.status⟩ := by
    cases hc' : c.target; rw [hc'] at hTr; simp only [Node.mk.injEq, and_true]; exact hTr.symm
  rw [hct]
  exact h

/-- `runExtends_of_proposalLock` for the horizon-honest seats' HEADs of a slot `s > C.slot` with
`ts(s) + Δ ≤ z`. -/
theorem nextBallotsAbove_of_lock [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : HonestProposal r i C) (hu : u ≤ C.slot)
    (lock : ∃ l n, HonestFastLock r C.slot l n ∧ l.slot = C.slot ∧
      l.target = ⟨C.root, .pending⟩ ∧ r.2.cutTime n ≤ z)
    {s : Nat} (hs : C.slot < s) (hsz : slotStart r s + r.1.ΔAC ≤ z) :
    NextBallotsAbove r C.root s := by
  refine nextBallotsAbove_iff.mpr fun c jc hc _ _ hcs => ?_
  refine runExtends_of_proposalLock hv hnc hD hAdm hC hu lock hc ?_ (hcs ▸ hs)
  have h := (emittedAt_time hv hc).2
  rw [hcs] at h
  change r.2.cutTime (jc + 1) ≤ slotStart r s + r.1.ΔAC at h
  linarith

/-- **The regular close of a unanimous post-drain proposal installs its fast lock.** In an
admissible run drained at `u`, for an honest proposal `C` with `u ≤ C.slot` whose slot's honest
HEADs all target `⟨C, PENDING⟩` (`HeadsTargetProposal`), with `C`'s regular close
`ts(C.slot + 1) + 2Δ` by `z`, an honest node holds the fast lock on `⟨C, PENDING⟩` of slot
`C.slot` at a cut by `z`. The named inputs are the proposal on the next casters' lines
(`NextCastLine`) and on the close readers' lines (`CloseLine`), and a reader ready at the close.
The close installs the lock (`final_anchor_regular_lock_of_emitted`, with the reader's locks
comparable by `closeStoredLocks_of_lines`), read at the close's end cut
(`regularCall_at_endCut`). -/
theorem closeLock_of_drained [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : HonestProposal r i C) (hu : u ≤ C.slot) (heads : HeadsTargetProposal r C)
    (castLine : NextCastLine r C) (closeLine : CloseLine r C)
    (ready : ∃ y, ReadyRead ep r y (slotStart r C.slot + 6 * r.1.ΔAC))
    (hclose : slotStart r (C.slot + 1) + 2 * r.1.ΔAC ≤ z) :
    ∃ l n, HonestFastLock r C.slot l n ∧ l.slot = C.slot ∧
      l.target = ⟨C.root, .pending⟩ ∧ r.2.cutTime n ≤ z := by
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
  exact ⟨_, _, honestFastLock_iff.mpr ⟨hcut.1, y, hcut.2, hl ▸ hle, rfl, le_rfl⟩, rfl, rfl,
    hnt.trans (by linarith only [hclose, h6])⟩

/-- `closeLock_of_drained`, then `nextBallotsAbove_of_lock`. -/
theorem nextBallotsAbove_of_drained [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : HonestProposal r i C) (hu : u ≤ C.slot) (heads : HeadsTargetProposal r C)
    (castLine : NextCastLine r C) (closeLine : CloseLine r C)
    (ready : ∃ y, ReadyRead ep r y (slotStart r C.slot + 6 * r.1.ΔAC))
    {s : Nat} (hs : C.slot < s) (hsz : slotStart r s + 2 * r.1.ΔAC ≤ z) :
    NextBallotsAbove r C.root s := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hclose : slotStart r (C.slot + 1) + 2 * r.1.ΔAC ≤ z := by
    have : slotStart r (C.slot + 1) ≤ slotStart r s :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hs) (by linarith only [hΔ])
    linarith only [this, hsz]
  exact nextBallotsAbove_of_lock hv hnc hD hAdm hC hu
    (closeLock_of_drained hv hnc hD hAdm hC hu heads castLine closeLine ready hclose) hs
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

/-- **Named input: no block strictly above `C` is finalized by `C`'s regular close**: a store
honest at a cut by `ts(C.slot + 1) + 2Δ` whose finalized block is at or above `C` has `C` itself
finalized. -/
def FloorNotPast (r : (epbsSystem ep V).Run) (C : Beacon (Fintype.card V)) : Prop :=
  ∀ v k, k ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime k) →
    r.2.cutTime k ≤ slotStart r (C.slot + 1) + 2 * r.1.ΔAC →
    Goldilocks.Anc (HonestBlocks r) C (Reads.atCut r v k).node.fg.F →
    (Reads.atCut r v k).node.fg.F = C

theorem floorNotPast_iff {C : Beacon (Fintype.card V)} : FloorNotPast r C ↔
    ∀ v k, k ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime k) →
      r.2.cutTime k ≤ slotStart r (C.slot + 1) + 2 * r.1.ΔAC →
      Goldilocks.Anc (HonestBlocks r) C (Reads.atCut r v k).node.fg.F →
      (Reads.atCut r v k).node.fg.F = C := Iff.rfl

/-- **Nothing strictly above a block `C` is finalized by `ts(C.slot + 1) + 2Δ`.** A
finalized block other than genesis is two slots below a block of its store (`store_F_slot`);
a store at a cut before `ts(C.slot + 2)` holds blocks of slot at most `C.slot + 1`
(`lockSlot_atCut`); a block strictly above `C` has a larger slot, and genesis is below `C`. -/
theorem floorNotPast_of_run (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) (C : Beacon (Fintype.card V)) : FloorNotPast r C := by
  refine floorNotPast_iff.mpr fun v k hk hvk hkt hCF => ?_
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hsubH := honestBlocks_subset_held (r := r)
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v k)).1
  have hsub := store_subset_honestBlocks hv hk hvk
  obtain ⟨hFm, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hr
  by_contra hne
  have hlt : C.slot < (Reads.atCut r v k).node.fg.F.slot :=
    ((hCF.mono hsubH).slot_le hcoh).2 (fun h => hne h.symm)
  rcases store_F_slot hr with hg | ⟨Y, hY, hYs⟩
  · obtain ⟨-, hcohS, hgm, -⟩ := Goldilocks.Store.accepted_tree _ _ _ _ hr
    have hFg := hcohS.1 hFm hgm hg
    rw [hFg] at hlt
    exact absurd hlt (Nat.not_lt_zero _)
  · have hT : ∀ j < k, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
        e.time < 4 * r.1.ΔAC * ((C.slot + 1 + 1 : Nat) : Int) := by
      intro j hj e he _ _
      rw [← Family.evtTime_of he]
      have h1 : evtTime r j ≤ r.2.cutTime k := cutTime_le hv (by omega) hk
      have h2 : slotStart r (C.slot + 1 + 1) = slotStart r (C.slot + 1) + 4 * r.1.ΔAC := by
        simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      change evtTime r j < slotStart r (C.slot + 1 + 1)
      linarith
    have hYl := (AC.lockSlot_iff.mp (Family.lockSlot_atCut r hv v hk (C.slot + 1) hT)).1 Y hY
    omega

/-- **The next casters' line of a post-drain proposal from `SlotBallotsAbove`.** At an honest HEAD
cast of slot `C.slot + 1` whose earlier such casts extend `⟨C, PENDING⟩`, the high joint locks
held before the cast are on `C`'s line (`highLock_rootsComparable_of_slotBallots` up to `C`'s
slot; a lock of slot `C.slot + 1` has an earlier such cast as its counted ballot). So the cast
store's and the post-cast finalized blocks are comparable with `C` (`castFinalized_comparable`),
hence below it (`FloorNotPast`); `C` is relayed before the freeze
(`line_stored_before_cast_freeze`) and in the cast frame's viable tree (`castLine_viable`). -/
theorem nextCastLine_of_slotBallots [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : HonestProposal r i C) (hu : u ≤ C.slot) (hsb : NextBallotsAbove r C.root C.slot)
    (hz2 : slotStart r (C.slot + 1) + 2 * r.1.ΔAC ≤ z) (floor : FloorNotPast r C) :
    NextCastLine r C := by
  refine nextCastLine_iff.mpr fun {v j q a} hq hqa has hy hEarlier => Or.inr ?_
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
  have hcoh := heldBlocks_coherent hv hnc
  have hsubH := honestBlocks_subset_held (r := r)
  have hk2 := ep.two_le_k
  have hgk := gstSlot_add_le_of_drained hD
  have hpos : 0 < C.slot := by omega
  have hCH := honestProposal_mem_honestBlocks hv hnc hC hpos
  have hstep : slotStart r (C.slot + 1) = slotStart r C.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  obtain ⟨hsend, -, hjlo, hjhi⟩ := head_cast_sends hv hq hqa
  have hjl : j < r.2.events.length := hsend.2.1
  rw [has] at hjlo hjhi
  change slotStart r (C.slot + 1) ≤ evtTime r j at hjlo
  change evtTime r j ≤ slotStart r (C.slot + 1) + r.1.ΔAC at hjhi
  have hjz : evtTime r j ≤ z := by linarith
  have hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)) := hy
  have hcutj : r.2.cutTime j ≤ evtTime r j := cutTime_le hv (Nat.le_succ j) hjl
  -- the high joint locks held before the cast are on `C`'s line
  have lines : ∀ l n, n ≤ j →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      RootsComparable r l.target.root C.root := by
    intro l n hnj hl
    have hn : n ≤ r.2.events.length := by omega
    have hnt : r.2.cutTime n ≤ evtTime r j := (cutTime_le hv hnj hjl.le).trans hcutj
    rcases Nat.lt_or_ge C.slot l.slot with hlt | hle
    swap
    · exact highLock_rootsComparable_of_slotBallots hv hnc hD hC hu
        (by linarith) hsb hl hn (hnt.trans hjz) hle
    · have hls : l.slot ≤ C.slot + 1 := jointLock_slot_le_of_cutTime hv (highLock_iff.mp hl).1
        hn (c := C.slot + 1) (by
          have : slotStart r (C.slot + 1 + 1) = slotStart r (C.slot + 1) + 4 * r.1.ΔAC := by
            simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
          change r.2.cutTime n < slotStart r (C.slot + 1 + 1)
          linarith)
      have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1
        (g_le_floor g (4 * r.1.ΔAC) hL)
      obtain ⟨⟨R, hR, hRr⟩, c, jc, hjcn, hc, hcs, hext, hch, hcseat⟩ :=
        refinedCountedBefore_of_run_horizon hv hF3 l n (highLock_iff.mp hl).1
      have hls' : l.slot = C.slot + 1 := by omega
      have hCc := ballotAbove_of_runExtends_pending hv hnc hCH
        (hEarlier c jc (by omega) hc hch (hls' ▸ hcseat) (hcs.trans hls'))
      have hab : BallotAbove r l.target.root c := by
        obtain ⟨B0, -, hE⟩ := runExtends_iff.mp hext
        have hxe : l.target = ⟨R.root, l.target.status⟩ := by
          cases hlt' : l.target; rw [hlt'] at hRr; simp only [Node.mk.injEq, and_true]
          exact hRr.symm
        rw [hxe] at hE
        obtain ⟨T, hT, hTr, hRT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩)
          (hcoh.1.mono hsubH) hR hE
        exact ballotAbove_iff.mpr ⟨R, hR, hRr, T, hT, hTr, hRT⟩
      exact rootsComparable_of_common_ballot hcoh hab hCc
  have hA := attSourcedByLock_of_drained hv hnc hD
  have hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V := hD.2.2.1.2.1.1
  -- `C` is high, held by its proposer after the proposal
  have hCz : slotStart r C.slot ≤ z := by linarith
  obtain ⟨x, i', hi', hx, X, hX, hXr, hXh⟩ :=
    highAt_iff.mp (highAt_proposal_of_drained hv hnc hD hAdm hC hu hCz)
  obtain rfl : C = X := hcoh.1 (hsubH hCH)
    (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨x, i', hX⟩) hXr.symm
  -- the post-cast finalized block is below `C`
  set L := Reads.atCut r v (j + 1)
  have hLr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1
  have hLsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hjl) hvh
  have hpost : Goldilocks.Anc (HonestBlocks r) L.node.fg.F C := by
    rcases castFinalized_comparable hv hnc hf hA hi' hx hX hXh hjl hvh hLr (fun _ h => h)
      lines with h | h
    · have hFC := (floorNotPast_iff.mp floor) v (j + 1) (Nat.succ_le_of_lt hjl) hvh
        (by change evtTime r j ≤ _; linarith) h
      rw [hFC]
      exact .refl
    · exact h
  have hpre := ((Family.F_anc_le hv v (Nat.le_succ j)).mono hLsub).trans hpost
  -- relayed before the freeze
  have hheld := proposal_held_after hv hnc hC hpos
  have hil : i < r.2.events.length := (Family.tick_isCall hv hC.1.1).1
  have hti : evtTime r i = slotStart r C.slot := proposed_evtTime hC.1
  have hyC : r.2.point.HonestAt (r.2.key C.proposer) (r.2.cutTime (i + 1)) := fun hf =>
    hC.2 (r.2.point.faultyAt_mono (show evtTime r i ≤ _ by rw [hti]; linarith) hf)
  have hg1 : g ≤ 4 * r.1.ΔAC * ((a.slot - 1 : Nat) : Int) :=
    (gst_le_of_drained hD).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show u - ep.k ≤ a.slot - 1 by omega)) hL.le)
  obtain ⟨k, hkj, hkB, hkt⟩ := line_stored_before_cast_freeze hv hD.2.2.2.1.1 hy hjz hq hqa
    hg1 (l := C.slot) (by omega)
    ⟨_, i + 1, Nat.succ_le_of_lt hil, hyC, hheld, by
      change evtTime r i ≤ _; rw [hti]; exact le_add_of_nonneg_right hΔ.le⟩ hpre
  obtain ⟨-, hfreeze, -⟩ := cast_times hv hq hqa (by omega)
  refine ⟨hpost, ⟨k, hkj, hkB, hfreeze.symm ▸ hkt⟩, ?_⟩
  -- in the cast frame's viable tree
  obtain ⟨st, hst, hbt, hqf, hlo, hhi, hFF, -, hσ⟩ := Family.castStore_in_cut hq hqa
  have hsth : st.tree ⊆ HonestBlocks r := fun _ h => hLsub (hhi h)
  have hCst : C ∈ st.tree := hlo (Family.fg_blocks_mono hv _ hkj hkB)
  have hFst : Goldilocks.Anc (HonestBlocks r) st.F C :=
    (hFF.mono hLsub).trans hpost
  have hcohH : Goldilocks.Coherent (HonestBlocks r) := hcoh.mono hsubH
  have hFC : st.Anc st.F C := ProtocolBlocks.anc_of_anc_universe hst hcohH hsth hFst hCst
  have hh : resetHeight r g + 1 ≤ (st.σ C.root).h := by
    rw [hσ C hCst]
    exact height_lt_of_highAnchor hv hnc hCH (highAt_iff.mpr ⟨x, i', hi', hx, C, hX, rfl, hXh⟩)
      .refl (hhi hCst)
  have hT := honestTargetsOnLineBefore_of_lines hcoh hA (k := j)
    (fun l n hn hl => lines l n hn hl)
  have hline := castLine_viable hv hnc hf hjl hT hst hhi
  have hcohs := (Goldilocks.Store.accepted_tree _ _ _ st hst).2.1
  have hRoot : Set.InjOn (fun Y : Beacon _ => Y.root) st.toFrame.tree :=
    fun Y hY Z hZ h => hcohs.1 hY.1 hZ.1 h
  have hFm : st.toFrame.F ∈ st.toFrame.tree :=
    ⟨(Goldilocks.Store.cache_invariants _ _ _ st hst).1, .refl⟩
  rw [hqf]
  refine viableTree_erase hRoot hFm ⟨hCst, hFC⟩ ?_ ⟨C, ⟨hCst, hFC⟩, rfl⟩ ⟨C, ⟨hCst, hFC⟩, rfl⟩
    (anc_erase (Goldilocks.Anc.restrict .refl hFC)) .refl
  obtain ⟨-, -, W, hW, hWv, hXW⟩ := hline C hCst hFC .refl hh
  intro B₀ hB₀ hFB₀ hB₀B
  have hB₀W : st.toFrame.Anc B₀ W := hB₀B.trans hXW
  have hFW : st.toFrame.Anc st.toFrame.F W := hFB₀.trans hB₀W
  have hWt : W ∈ st.toFrame.tree := ⟨hW, Goldilocks.Anc.mono (fun _ h => h.1) hFW⟩
  exact ⟨hB₀, hFB₀, W, ⟨hWt, ⟨W, hWt, rfl⟩⟩, hWv, hB₀W⟩

/-- **The close readers' line of a post-drain proposal from `SlotBallotsAbove` and the next slot's
ballots.** At an honest tick at `C`'s regular close, the high joint locks held before it are on
`C`'s line (up to `C`'s slot by `highLock_rootsComparable_of_slotBallots`; a lock of slot
`C.slot + 1` has an honest HEAD of that slot as its counted ballot), so the post-tick finalized
block is below `C` (`castFinalized_comparable`, `FloorNotPast`), and `C` was relayed to the reader
by the freeze (`line_stored_before_freeze_call`). -/
theorem closeLine_of_slotBallots [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : HonestProposal r i C) (hu : u ≤ C.slot) (hsb : NextBallotsAbove r C.root C.slot)
    (hnext : NextBallotsAbove r C.root (C.slot + 1))
    (hz2 : slotStart r (C.slot + 1) + 2 * r.1.ΔAC ≤ z) (floor : FloorNotPast r C) :
    CloseLine r C := by
  refine closeLine_iff.mpr fun y j hj hy => ?_
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
  have hcoh := heldBlocks_coherent hv hnc
  have hsubH := honestBlocks_subset_held (r := r)
  have hk2 := ep.two_le_k
  have hgk := gstSlot_add_le_of_drained hD
  have hpos : 0 < C.slot := by omega
  have hCH := honestProposal_mem_honestBlocks hv hnc hC hpos
  have hstep : slotStart r (C.slot + 1) = slotStart r C.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hj).1
  have hjt : evtTime r j = slotStart r (C.slot + 1) + 2 * r.1.ΔAC := Family.evtTime_of hj
  have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  have hvh : r.2.point.HonestAt y (r.2.cutTime (j + 1)) := hyj
  have hcutj : r.2.cutTime j ≤ evtTime r j := cutTime_le hv (Nat.le_succ j) hjl
  have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_floor g (4 * r.1.ΔAC) hL)
  have lines : ∀ l n, n ≤ j →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      RootsComparable r l.target.root C.root := by
    intro l n hnj hl
    have hn : n ≤ r.2.events.length := by omega
    have hnt : r.2.cutTime n ≤ evtTime r j := (cutTime_le hv hnj hjl.le).trans hcutj
    rcases Nat.lt_or_ge C.slot l.slot with hlt | hle
    swap
    · exact highLock_rootsComparable_of_slotBallots hv hnc hD hC hu
        (by linarith) hsb hl hn (by linarith) hle
    · have hls : l.slot ≤ C.slot + 1 := jointLock_slot_le_of_cutTime hv (highLock_iff.mp hl).1
        hn (c := C.slot + 1) (by
          have : slotStart r (C.slot + 1 + 1) = slotStart r (C.slot + 1) + 4 * r.1.ΔAC := by
            simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
          change r.2.cutTime n < slotStart r (C.slot + 1 + 1)
          linarith)
      obtain ⟨⟨R, hR, hRr⟩, c, jc, -, hc, hcs, hext, hch, hcseat⟩ :=
        refinedCountedBefore_of_run_horizon hv hF3 l n (highLock_iff.mp hl).1
      have hls' : l.slot = C.slot + 1 := by omega
      have hCc := ballotAbove_of_runExtends_pending hv hnc hCH
        (nextBallotsAbove_iff.mp hnext c jc hc hch (hls' ▸ hcseat) (hcs.trans hls'))
      have hab : BallotAbove r l.target.root c := by
        obtain ⟨B0, -, hE⟩ := runExtends_iff.mp hext
        have hxe : l.target = ⟨R.root, l.target.status⟩ := by
          cases hlt' : l.target; rw [hlt'] at hRr; simp only [Node.mk.injEq, and_true]
          exact hRr.symm
        rw [hxe] at hE
        obtain ⟨T, hT, hTr, hRT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩)
          (hcoh.1.mono hsubH) hR hE
        exact ballotAbove_iff.mpr ⟨R, hR, hRr, T, hT, hTr, hRT⟩
      exact rootsComparable_of_common_ballot hcoh hab hCc
  have hA := attSourcedByLock_of_drained hv hnc hD
  have hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V := hD.2.2.1.2.1.1
  have hCz : slotStart r C.slot ≤ z := by linarith
  obtain ⟨x, i', hi', hx, X, hX, hXr, hXh⟩ :=
    highAt_iff.mp (highAt_proposal_of_drained hv hnc hD hAdm hC hu hCz)
  obtain rfl : C = X := hcoh.1 (hsubH hCH)
    (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨x, i', hX⟩) hXr.symm
  have hLr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).1
  have hLsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hjl) hvh
  have hpost : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (j + 1)).node.fg.F C := by
    rcases castFinalized_comparable hv hnc hf hA hi' hx hX hXh hjl hvh hLr (fun _ h => h)
      lines with h | h
    · have hFC := (floorNotPast_iff.mp floor) y (j + 1) (Nat.succ_le_of_lt hjl) hvh
        (by change evtTime r j ≤ _; linarith) h
      rw [hFC]
      exact .refl
    · exact h
  have hpre := ((Family.F_anc_le hv y (Nat.le_succ j)).mono hLsub).trans hpost
  -- relayed by the freeze
  have hheld := proposal_held_after hv hnc hC hpos
  have hil : i < r.2.events.length := (Family.tick_isCall hv hC.1.1).1
  have hti : evtTime r i = slotStart r C.slot := proposed_evtTime hC.1
  have hyC : r.2.point.HonestAt (r.2.key C.proposer) (r.2.cutTime (i + 1)) := fun hf =>
    hC.2 (r.2.point.faultyAt_mono (show evtTime r i ≤ _ by rw [hti]; linarith) hf)
  have hgC : g ≤ 4 * r.1.ΔAC * C.slot :=
    (gst_le_of_drained hD).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show u - ep.k ≤ C.slot by omega)) hL.le)
  obtain ⟨k, hkj, hkB, -⟩ := line_stored_before_freeze_call hv hD.2.2.2.1.1 hyj
    (by linarith) (Family.tick_isCall hv hj) hgC
    (by change slotStart r C.slot + 3 * r.1.ΔAC ≤ evtTime r j; rw [hjt]; linarith)
    (restarts_le_of_healthy hv hD.2.2.1 hgC y j) (l := C.slot) le_rfl
    ⟨_, i + 1, Nat.succ_le_of_lt hil, hyC, hheld, by
      change evtTime r i ≤ _; rw [hti]; exact le_add_of_nonneg_right hΔ.le⟩ hpre
  have hCj : C ∈ (Reads.atCut r y j).node.fg.tree := Family.fg_blocks_mono hv _ hkj hkB
  have hyj' : r.2.point.HonestAt y (r.2.cutTime j) :=
    fun hf => hyj (r.2.point.faultyAt_mono hcutj hf)
  have hjsub := store_subset_honestBlocks hv hjl.le hyj'
  have hjr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  exact ⟨⟨hCj, ProtocolBlocks.anc_of_anc_universe hjr (hcoh.mono hsubH) hjsub hpre hCj⟩, hpost⟩

/-- **A reader is ready at `C`'s regular close in a drained run**: an honest seat of `C`'s
committee is honest and awake there, and the catch-up `cDur = 19Δ` has elapsed since the GST
(`readyRead_of_healthy`). -/
theorem closeReady_of_drained [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    {g aR z : Time} {u : Nat} (hD : DrainedAt ep r g aR u z) {C : Beacon (Fintype.card V)}
    (hu : u ≤ C.slot) (hz : slotStart r C.slot + 6 * r.1.ΔAC ≤ z) :
    ∃ y, ReadyRead ep r y (slotStart r C.slot + 6 * r.1.ΔAC) := by
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
  have hk2 := ep.two_le_k
  have hgk := gstSlot_add_le_of_drained hD
  have hzH : z ≤ r.2.horizon := hD.2.2.2.2.2
  set t := slotStart r C.slot + 6 * r.1.ΔAC
  -- the GST is far before `C`'s slot
  set q := ((max g 0) / (4 * r.1.ΔAC)).toNat
  have hq0 : 0 ≤ max g 0 / (4 * r.1.ΔAC) := Int.ediv_nonneg (le_max_right g 0) hL.le
  have hlt := Int.lt_ediv_add_one_mul_self (max g 0) hL
  have hqe : ((q : Nat) : Int) = max g 0 / (4 * r.1.ΔAC) := Int.toNat_of_nonneg hq0
  have hmax : max g 0 + 19 * r.1.ΔAC + 1 ≤ t := by
    have h1 : (((q + 5 : Nat)) : Int) ≤ (C.slot : Int) := by
      exact_mod_cast (by omega : q + 5 ≤ C.slot)
    have h2 : max g 0 < (((q : Nat) : Int) + 1) * (4 * r.1.ΔAC) := by rw [hqe]; exact hlt
    change max g 0 + 19 * r.1.ΔAC + 1 ≤ 4 * r.1.ΔAC * C.slot + 6 * r.1.ΔAC
    push_cast at h1
    nlinarith
  -- an honest seat of `C`'s committee
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (σ := C.slot)
    (by linarith [le_max_left g 0, show slotStart r C.slot = 4 * r.1.ΔAC * C.slot from rfl])
  have hcard : (r.2.sel (.c1 C.slot)).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 C.slot)
    change (r.2.sel (.c1 C.slot)).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hhalf := (committeeHonestHalf_iff.mp hF) C.slot le_rfl (by
    change slotStart r C.slot ≤ _; linarith)
  obtain ⟨k, -, hkh⟩ : ∃ k ∈ r.2.sel (.c1 C.slot),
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
  have ht0 : 0 ≤ t := by
    have : (0 : Time) ≤ slotStart r C.slot :=
      Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
    linarith
  have htH : t ≤ r.2.horizon := hz.trans hzH
  have hyt : r.2.point.HonestAt (r.2.key k) t := fun hf => hkh (r.2.point.faultyAt_mono htH hf)
  refine ⟨r.2.key k, readyRead_of_healthy hD.2.2.1 ⟨ht0, htH, hyt, fun w hw hwt => ?_⟩ ?_⟩
  · have hwt' : w = t := le_antisymm hwt hw
    subst hwt'
    exact hD.2.2.1.2.1.2 _ t (by linarith only [hmax, hΔ]) htH hyt
  · change max g 0 + 19 * r.1.ΔAC + 1 ≤ t
    exact hmax

/-- **The honest ballots after a unanimous post-drain proposal extend it, all inputs discharged.**
`nextBallotsAbove_of_drained` with its line inputs discharged: `SlotBallotsAbove` from the
unanimity (`slotBallotsAbove_of_heads`), the next casters' line (`nextCastLine_of_slotBallots`),
the next slot's ballots (`nextBallots_of_castLine`), the close readers' line
(`closeLine_of_slotBallots`), the ready reader (`closeReady_of_drained`) and the floor bound
(`floorNotPast_of_run`). -/
theorem nextBallotsAbove_of_drained_heads [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : HonestProposal r i C) (hu : u ≤ C.slot) (heads : HeadsTargetProposal r C)
    {s : Nat} (hs : C.slot < s) (hsz : slotStart r s + 2 * r.1.ΔAC ≤ z) :
    NextBallotsAbove r C.root s := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  have hgk := gstSlot_add_le_of_drained hD
  have hpos : 0 < C.slot := by omega
  have floor := floorNotPast_of_run hv hnc C
  have hmono {a b : Nat} (hab : a ≤ b) : slotStart r a ≤ slotStart r b :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hab) (by linarith only [hΔ])
  have hstep : slotStart r (C.slot + 1) = slotStart r C.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hclose : slotStart r (C.slot + 1) + 2 * r.1.ΔAC ≤ z := by
    linarith only [hmono (show C.slot + 1 ≤ s by omega), hsz]
  have hh : HealthyRun r g := ⟨⟨hv, hnc⟩, ⟨avail, hAdm⟩, hD.2.2.1⟩
  have hg' : g ≤ slotStart r (C.slot - 1) :=
    (gst_le_of_drained hD).trans (hmono (by omega))
  have hsb := slotBallotsAbove_of_heads hv hnc hC hpos heads
  have hcast := nextCastLine_of_slotBallots hv hnc hD hAdm hC hu hsb hclose floor
  have hnext : NextBallotsAbove r C.root (C.slot + 1) :=
    nextBallotsAbove_iff.mpr (nextBallots_of_castLine hh hD.2.2.2.1.1 hD.2.2.2.2.2 hC hpos hg'
      hclose heads hcast)
  exact nextBallotsAbove_of_drained hv hnc hD hAdm hC hu heads hcast
    (closeLine_of_slotBallots hv hnc hD hAdm hC hu hsb hnext hclose floor)
    (closeReady_of_drained hv hD hu (by linarith only [hclose, hstep])) hs hsz

/-- **Every high joint lock held by `z` is on a unanimous post-drain proposal's line.** In an
admissible run drained at `u`, for an honest proposal `C` with `u ≤ C.slot` whose slot's honest
HEADs all target `⟨C, PENDING⟩`, with `C`'s regular close `ts(C.slot + 1) + 2Δ` by `z`: every high
joint lock of floor `slot(g) + 3` held at a cut by `z` is root-comparable with `C`. A lock up to
`C`'s slot by `highLock_rootsComparable_of_slotBallots`; a later lock has an honest counted ballot
of its slot, emitted before it, which extends `⟨C, PENDING⟩` (the close's fast lock on `C`,
`closeLock_of_drained` with its inputs discharged, and `runExtends_of_proposalLock`). -/
theorem highLock_rootsComparable_of_drained_heads [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : HonestProposal r i C) (hu : u ≤ C.slot) (heads : HeadsTargetProposal r C)
    (hclose : slotStart r (C.slot + 1) + 2 * r.1.ΔAC ≤ z)
    {l : Lock} {n : Nat} (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z) :
    RootsComparable r l.target.root C.root := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
  have hcoh := heldBlocks_coherent hv hnc
  have hsubH := honestBlocks_subset_held (r := r)
  have hk2 := ep.two_le_k
  have hgk := gstSlot_add_le_of_drained hD
  have hpos : 0 < C.slot := by omega
  have hmono {a b : Nat} (hab : a ≤ b) : slotStart r a ≤ slotStart r b :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hab) hL.le
  have hstep : slotStart r (C.slot + 1) = slotStart r C.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hh : HealthyRun r g := ⟨⟨hv, hnc⟩, ⟨avail, hAdm⟩, hD.2.2.1⟩
  have hg' : g ≤ slotStart r (C.slot - 1) :=
    (gst_le_of_drained hD).trans (hmono (by omega))
  have hsb := slotBallotsAbove_of_heads hv hnc hC hpos heads
  rcases Nat.lt_or_ge C.slot l.slot with hlt | hle
  swap
  · exact highLock_rootsComparable_of_slotBallots hv hnc hD hC hu (by linarith) hsb hl hn hnz hle
  have floor := floorNotPast_of_run hv hnc C
  have hcast := nextCastLine_of_slotBallots hv hnc hD hAdm hC hu hsb hclose floor
  have hnext : NextBallotsAbove r C.root (C.slot + 1) :=
    nextBallotsAbove_iff.mpr (nextBallots_of_castLine hh hD.2.2.2.1.1 hD.2.2.2.2.2 hC hpos hg'
      hclose heads hcast)
  have lock := closeLock_of_drained hv hnc hD hAdm hC hu heads hcast
    (closeLine_of_slotBallots hv hnc hD hAdm hC hu hsb hnext hclose floor)
    (closeReady_of_drained hv hD hu (by linarith only [hclose, hstep])) hclose
  have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_floor g (4 * r.1.ΔAC) hL)
  obtain ⟨⟨R, hR, hRr⟩, c, jc, hjcn, hc, hcs, hext, -, -⟩ :=
    refinedCountedBefore_of_run_horizon hv hF3 l n (highLock_iff.mp hl).1
  have hcz : r.2.cutTime (jc + 1) ≤ z := (cutTime_le hv (by omega) hn).trans hnz
  have hCc := ballotAbove_of_runExtends_pending hv hnc
    (honestProposal_mem_honestBlocks hv hnc hC hpos)
    (runExtends_of_proposalLock hv hnc hD hAdm hC hu lock hc hcz (hcs ▸ hlt))
  have hab : BallotAbove r l.target.root c := by
    obtain ⟨B0, -, hE⟩ := runExtends_iff.mp hext
    have hxe : l.target = ⟨R.root, l.target.status⟩ := by
      cases hlt' : l.target; rw [hlt'] at hRr; simp only [Node.mk.injEq, and_true]
      exact hRr.symm
    rw [hxe] at hE
    obtain ⟨T, hT, hTr, hRT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩)
      (hcoh.1.mono hsubH) hR hE
    exact ballotAbove_iff.mpr ⟨R, hR, hRr, T, hT, hTr, hRT⟩
  exact rootsComparable_of_common_ballot hcoh hab hCc

open Goldilocks Family in
/-- **The gap-two inputs of the final parent transfer from HEAD unanimity.** For every instance
of `FinalGapTwoInputs` whose earlier proposal `C` has HEAD unanimity at its slot
(`HeadsTargetProposal`), take `B = C`: `C` is high (`highAt_proposal_of_drained`), every high
joint lock before `D`'s proposal is on `C`'s line (`highLock_rootsComparable_of_drained_heads`),
the honest HEADs of `C.slot` and `C.slot + 1` extend `⟨C, PENDING⟩` (`slotBallotsAbove_of_heads`,
`nextBallotsAbove_of_drained_heads`), so `C` is below the accepting floor or viable at the proposal
read (`final_seed_viable_or_below_floor_of_lines`), and in the viable case the proposer's anchor
is comparable with `C` (`proposer_anchor_of_directional_votes`, as in
`final_gap_two_parent_of_next_ballots`). -/
theorem finalGapTwoInputs_of_heads {g a z : Time}
    (heads : ∀ u i (C : Beacon (Fintype.card V)), HealthyRun r g → DrainedAt ep r g a u z →
      HonestProposal r i C → u ≤ C.slot → slotStart r C.slot + 6 * r.1.ΔAC ≤ z →
      HeadsTargetProposal r C) :
    FinalGapTwoInputs r g a z := by
  refine ⟨fun u i j C D healthy drained hC proposed hu gap hCz hz p e he hc => ?_⟩
  intro s y U L raw Φ A
  classical
  obtain ⟨⟨hv, hnc⟩, ⟨avail, hAdm⟩, -⟩ := id healthy
  have : Nonempty V := ⟨y⟩
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  have hgk := gstSlot_add_le_of_drained drained
  have hpos : 0 < C.slot := by omega
  have hHT := heads u i C healthy drained hC hu hCz
  have hCH := honestProposal_mem_honestBlocks hv hnc hC hpos
  have hs : D.slot = s + 1 := gap
  have hstepC : slotStart r (C.slot + 1) = slotStart r C.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hstepD : slotStart r D.slot = slotStart r (C.slot + 1) + 4 * r.1.ΔAC := by
    rw [gap]; simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    push_cast; linarith only []
  have hclose : slotStart r (C.slot + 1) + 2 * r.1.ΔAC ≤ z := by linarith
  have hg : g ≤ slotStart r s := (gst_le_of_drained drained).trans
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega))
      (Int.mul_nonneg (by decide) hΔ.le))
  -- the honest HEADs of `C.slot` and `C.slot + 1`
  have hsb := slotBallotsAbove_of_heads hv hnc hC hpos hHT
  have hnext := nextBallotsAbove_of_drained_heads hv hnc drained hAdm hC hu hHT
    (s := C.slot + 1) (Nat.lt_succ_self _) hclose
  have high := highAt_proposal_of_drained hv hnc drained hAdm hC hu (by linarith)
  have hj := (List.getElem?_eq_some_iff.mp proposed.1.1).1
  have htime := proposed_evtTime proposed.1
  have lines : ∀ l n, n ≤ j →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      RootsComparable r l.target.root C.root := fun l n hn hl =>
    highLock_rootsComparable_of_drained_heads hv hnc drained hAdm hC hu hHT hclose hl
      (by omega) ((cutTime_le hv (by omega) (Nat.succ_le_of_lt hj)).trans
        (by change evtTime r j ≤ z; rw [htime]; exact hz))
  obtain ⟨hfg, half, emits⟩ := final_gap_two_predecessor (j := j) ⟨⟨hv, hnc⟩, ⟨avail, hAdm⟩,
    drained.2.2.1⟩ drained hu gap hz
  -- an honest seat's HEAD of slot `s`
  have hsy : slotStart r s ≤ r.2.horizon := by
    have := drained.2.2.2.2.2; linarith
  have bad := committeeHonestHalf_iff.mp half s le_rfl hsy
  let seats := r.2.sel (.c1 s)
  let honest := fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  let H := seats.filter honest
  have size := hv.selValid (.c1 s)
  change seats.card = min ep.headSeats (Fintype.card V) at size
  have hcard := Finset.card_filter_add_card_filter_not (s := seats) honest
  have majority : seats.card < 2 * H.card := by
    change 2 * (seats.filter fun k => ¬ honest k).card < min (Fintype.card V) ep.headSeats at bad
    rw [Nat.min_comm, ← size] at bad
    change seats.card < 2 * (seats.filter honest).card
    omega
  have casts : ∀ k ∈ H, honest k ∧ ∃ b i, b.signer = k ∧ b.slot = s ∧ EmittedAt r b i ∧
      RunExtends r ⟨C.root, .pending⟩ b.target := by
    intro k hk
    obtain ⟨hseat, hh⟩ := Finset.mem_filter.mp hk
    obtain ⟨b, i, hb, hkey, bs⟩ := emits k hseat hh
    exact ⟨hh, b, i, hkey, bs, hb, nextBallotsAbove_iff.mp hnext b i hb
      (hkey.symm ▸ hh) (hkey.symm ▸ hseat) bs⟩
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  obtain ⟨-, b, ib, -, hbs, hb, hdir⟩ := casts k hk
  rcases final_seed_viable_or_below_floor_of_lines ⟨⟨hv, hnc⟩, ⟨avail, hAdm⟩, drained.2.2.1⟩
      drained hCH high proposed hs hg hz hb hbs hdir lines he with hfloor | viable
  · exact Or.inl hfloor
  -- the viable case: `B = C`
  have hcall := isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1
  have votes := proposal_votes_of_emitted_casts ⟨hv, hnc⟩ drained proposed hs hg hz hcall H
    hfg viable casts
  have hΦ : Φ = eraseFrame (Node.frame (Reads.atCut r y j).node) := by
    change eraseFrame L.node.fg.toFrame = _
    rw [hfg]
    rfl
  obtain ⟨_, hR, _, hF, _⟩ := frame_wellFormed_atCut r y j
  have hroots : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree := by
    rw [hΦ]; exact hR
  have floor : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨C.root, .pending⟩ := by
    rw [hΦ]
    exact hF _ ⟨eraseBlock C, hΦ ▸ ⟨C, viable.1, rfl⟩, rfl⟩
  have hmajority : (params L).committeeSize ≤ 2 * H.card := by
    change min (Fintype.card V) ep.headSeats ≤ 2 * H.card
    rw [Nat.min_comm, ← size]
    exact majority.le
  have hslot : (params L).slot (slotStart r D.slot) = s + 1 :=
    congrArg (slotStart r) hs ▸ Consensus.EpbsGoldilocks.Family.slot_slotStart L s
  have recent := final_recent_lock_comparable_of_next_ballots ⟨hv, hnc⟩ proposed hs half
    (fun b i hb hh hseat hbs => nextBallotsAbove_iff.mp hnext b i hb hh hseat hbs) viable.1
  refine Or.inr ⟨hfg, C, viable, .refl, by omega, ?_, half, Nat.le_succ _, le_rfl, emits, ?_⟩
  · refine proposer_anchor_of_directional_votes hroots floor H hmajority (fun k hk => ?_) ?_
    · obtain ⟨b, held, key, support, path, _⟩ := votes k hk
      exact ⟨b, support, held, key, path⟩
    · intro l hl hls
      change (params L).slot (slotStart r D.slot) - 1 ≤ l.slot at hls
      rw [hslot, Nat.add_sub_cancel] at hls
      exact recent l hl hls
  · intro c jc hc hh hseat hlo hhi
    rcases (by omega : c.slot = C.slot ∨ c.slot = C.slot + 1) with h | h
    · exact nextBallotsAbove_iff.mp hsb c jc hc hh (h ▸ hseat) h
    · exact nextBallotsAbove_iff.mp hnext c jc hc hh (h ▸ hseat) h

end Consensus.EpbsGoldilocks

end
