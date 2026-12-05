module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.DeadlinePrefixWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposerFloorVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.PreFloorLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowConfDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The status of an older fast lock is carried to an honest proposal, in a frame window

`OlderFastStatusCarry r Q` at an honest proposal `Q` of the warm window (`B.slot + k ≤ Q.slot ≤
N`). A fast lock of slot in `[Q.slot − k, Q.slot − 2]` held at an honest cut before `ts(Q)` is a
written lock of floor `B.slot` (`lock_writer_atCut_fast`), carried to every later honest HEAD by the
combined induction (`runExtends_writtenAnyIH`, with the status step `statusCarryStepIH_writtenAny`).
Its target's block `R` and the proposer's finalized block `F` are both below the target of the
lock's counted ballot (`writtenAny_counted`, `callFloor_below_votes_of_seed`), so comparable.
When `F` is below `R`, the proposer's walk covers the target (`proposerLockInputs_of_carry_at`,
`proposerStatusCover_of_casts`), its line being in the walk domain because `R` is on the seed's
viable line (`lockLine_viable_of_ballot`, `proposerDomain_of_viable`); so the proposal refines
it (`runExtends_of_proposerStatusCover`). When `R` is strictly below `F`, the target refines the
proposal through `F` (`runExtends_proposal_of_below_finalized`, with an honest seat's cast target
above `F`, `exists_seatTarget_above_F`). -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A node refining-below another, read at an honest block of its root, gives an honest block of
the other's root above it. -/
private theorem honestAnc_of_runExtends' (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {X : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r)
    {x y : Node} (hxr : X.root = x.root) (h : RunExtends r x y) :
    ∃ Y ∈ HonestBlocks r, Y.root = y.root ∧ Goldilocks.Anc (HonestBlocks r) X Y := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨B0, -, hE⟩ := runExtends_iff.mp h
  have hxe : x = ⟨X.root, x.status⟩ := by
    cases x; simp only [Node.mk.injEq, and_true]; exact hxr.symm
  rw [hxe] at hE
  exact anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hX hE

open Goldilocks Classical in
/-- **The status of an older fast lock is carried to an honest proposal, in a frame window**
(`OlderFastStatusCarry r Q`), given the named inputs of the status step of the written locks
(`hSD`, `hSR`). -/
theorem olderFastStatusCarry_of_window {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B)
    (hSD : StatusDomainInput r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC))
    (hSR : StatusReadyInput r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC))
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQN : Q.slot ≤ N)
    (hBQ : B.slot + ep.k ≤ Q.slot) :
    OlderFastStatusCarry r Q := by
  rw [olderFastStatusCarry_iff]
  intro v n hn hvn hts l hl hf hk h2 hst
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  set z := slotStart r N + 2 * r.1.ΔAC with hzdef
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hsucc (u : Nat) : slotStart r (u + 1) = slotStart r u + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hmono' := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hcoh := honestBlocks_coherent hh.1
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hkp : (Family.params (Reads.atCut r v n)).k = ep.k := rfl
  rw [hkp] at hk
  -- the floor `σ = B.slot`
  have hσ1 : 1 ≤ B.slot := by
    by_contra h0
    have h1 := hmono hBs₀
    rw [show B.slot = 0 by omega] at h1
    simp only [slotStart, Nat.cast_zero, mul_zero] at h1
    have := le_max_right g 0
    have hg' : max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * s₀ := hg
    linarith
  have hgσ : g ≤ 4 * r.1.ΔAC * (B.slot - 1 : Nat) := by
    have h1 := hmono hBs₀
    have h2 := hsucc (B.slot - 1)
    rw [show B.slot - 1 + 1 = B.slot by omega] at h2
    have := le_max_left g 0
    change g ≤ slotStart r (B.slot - 1)
    linarith
  have hgσ' : g ≤ 4 * r.1.ΔAC * B.slot :=
    hgσ.trans (hmono (show B.slot - 1 ≤ B.slot by omega))
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  have hCH := committeeHonestHalf_of_healthy_gst hv hh.2.2 hgσ'
  have hzH : z ≤ r.2.horizon := hb
  have hmargin := horizon_faults_below_intersection hh.2.2.2.1.1
  have hCz : slotStart r Q.slot ≤ z := by
    have := hmono hQN; linarith only [this, hΔ]
  have hσl : B.slot ≤ l.slot := by omega
  -- the combined carry of the written locks of floor `B.slot`
  have hFG := fgAtCast_writtenAny hv hnc hW hh.1 hmargin hnet hzH hh.2.2 hCH hσ1 hgσ
    (hmono hBs₀) le_rfl
  have hDom := confWalkDomainPending_writtenAny hh hnet hzH hCH hW
    (show max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ from hg) le_rfl ⟨i', B, hB, hcasts, hBs₀, le_rfl⟩
  have hAnc := confAnchorPendingNode_writtenAny hh hnet hzH hCH hσ1 hgσ
    (preFloorCasterLocks_of_frameWindow hh hnet hzH le_rfl hW hg le_rfl hB hBs₀ hcasts)
  have hSt := statusCarryStepIH_writtenAny hh hnet hb hW hg hB hBs₀ hcasts hSD hSR
  have hcarry := runExtends_writtenAnyIH hv hnc hnet hzH hh.2.2 hCH hσ1 hgσ hFG hDom hAnc hSt
  obtain ⟨v₀, k₀, q₀, x₀, hW₀, hko₀, hfw₀⟩ := lock_writer_atCut_fast hv hn hvn hl
  have hlW : WrittenAny r B.slot z l n :=
    ⟨⟨v₀, k₀, q₀, x₀, hW₀, hko₀, hfw₀⟩, hσl, hn, hts.le.trans hCz⟩
  have habove : ∀ a j, EmittedAt r a j → Q.slot - 1 ≤ a.slot →
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * Q.slot → RunExtends r l.target a.target :=
    fun a j ha has hjt => (hcarry l n hlW a j ha (hjt.trans hCz) (by omega)).2
  obtain ⟨⟨R, hR, hRr⟩, c, ic, -, hc, hcs, hlc, -, hch⟩ :=
    writtenAny_counted hv hnc hnet hzH hh.2.2 hCH hσ1 hgσ hlW
  -- the proposer's call and store
  set w := r.2.key Q.proposer with hwdef
  set s := Q.slot - 1 with hsdef
  have hQs : Q.slot = s + 1 := by omega
  have hpos : 0 < Q.slot := by omega
  obtain ⟨pp, e, he, -⟩ := proposal_call_logged hQ.1 hpos
  have hpp := (List.getElem?_eq_some_iff.mp he).1
  have h0 : 0 < (eventLog r w i).length := lt_of_le_of_lt (Nat.zero_le _) hpp
  have hcall : IsCall r w i := isCall_of_log_index hpp
  have hil : i < r.2.events.length := hcall.1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hyi : r.2.point.HonestAt w (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  have hwc : r.2.point.HonestAt w (r.2.cutTime i) := fun hf => hyi (r.2.point.faultyAt_mono
    (hmono' i (i + 1) (Nat.le_succ i) hil) hf)
  have hcut : HonestCut r w i := ⟨hil.le, hwc⟩
  have hilo : slotStart r s₀ ≤ evtTime r i := by rw [hit]; exact hmono (by omega)
  have hihi : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC := by rw [hit]; linarith only [hCz]
  have hQH : Q ∈ HonestBlocks r := honestProposal_mem_honestBlocks hv hnc hQ hpos
  have hgs : g ≤ 4 * r.1.ΔAC * s := hgσ'.trans (hmono (show B.slot ≤ s by omega))
  have hrs : ∀ k ≤ i, RestartAt r w k → evtTime r k ≤ 4 * r.1.ΔAC * s := by
    intro k _ hk'
    obtain ⟨t, ht'⟩ := Family.restart_event hv hk'
    rw [Family.evtTime_of ht']
    have h1 := restart_event_le_gst_of_healthy hv hh.2.2 (List.mem_of_getElem? ht')
    have h2 := hmono (show B.slot ≤ s by omega)
    have h3 := hmono hBs₀
    change t ≤ slotStart r s
    linarith only [h1, h2, h3, hg, hΔ]
  have hFs : CommitteeHonestHalf r s := committeeHonestHalf_of_healthy_gst hv hh.2.2 hgs
  have hzs : 4 * r.1.ΔAC * (s : Time) + 3 * r.1.ΔAC ≤ z := by
    have := hmono (show s + 1 ≤ N by omega); rw [hsucc] at this
    change 4 * r.1.ΔAC * (s : Time) + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (N : Time) at this
    rw [hzdef]
    change _ ≤ 4 * r.1.ΔAC * (N : Time) + 2 * r.1.ΔAC
    linarith only [this, hΔ]
  have hcast := honest_seat_casts hv hzH hh.2.2.2.1.2 s (by omega)
    (hgσ.trans (hmono (show B.slot - 1 ≤ s - 1 by omega))) hzs
  have callFloor := callFloor_below_votes_of_seed hh hnet hb hW hg le_rfl hB hBs₀ (by omega)
    hcasts h0 hyi hilo hihi
  have hFB : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ D ∈ HonestBlocks r, D.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r w i).node.fg.F D :=
    fun a j ha has _ D hD hDr => callFloor a j ha (by omega) (by omega) D hD hDr
  have hShape : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ D ∈ HonestBlocks r, D.root = a.target.root →
        D.slot ≤ a.slot ∧ (D.slot = a.slot → a.target.status = .pending) :=
    fun a j ha _ _ D hD hDr =>
      honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) a j ha D hD hDr
  have hzi : evtTime r i ≤ z := hihi
  -- `R` and the proposer's finalized block `F` are below the counted ballot's target block
  have hFH : (Reads.atCut r w i).node.fg.F ∈ HonestBlocks r :=
    store_subset_honestBlocks hv hil.le hwc
      (Store.cache_invariants _ _ _ _ (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w i)).1).1
  obtain ⟨T, hT, hTr, hRT⟩ := honestAnc_of_runExtends' hv hnc hR hRr hlc
  have hFT := callFloor c ic hc (by omega) (by omega) T hT hTr
  have hsplit : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r w i).node.fg.F R ∨
      (Goldilocks.Anc (HonestBlocks r) R (Reads.atCut r w i).node.fg.F ∧
        R ≠ (Reads.atCut r w i).node.fg.F) := by
    rcases Goldilocks.Anc.total hcoh hFT hRT with h | h
    · exact Or.inl h
    · by_cases hne : R = (Reads.atCut r w i).node.fg.F
      · exact Or.inl (hne ▸ .refl)
      · exact Or.inr ⟨h, hne⟩
  rcases hsplit with hFR | ⟨hRF, hne⟩
  · -- `F` below `R`: the proposer's walk covers the target
    have hlF : ∀ R' ∈ HonestBlocks r, R'.root = l.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r w i).node.fg.F R' := by
      intro R' hR' hR'r
      obtain rfl : R' = R := hinj hR' hR (hR'r.trans hRr.symm)
      exact hFR
    -- an honest seat of slot `s` casts a ballot above the target
    obtain ⟨kk, hkk, hkkH⟩ : ∃ kk ∈ r.2.sel (.c1 s),
        r.2.point.HonestAt (r.2.key kk) r.2.horizon := by
      by_contra hall
      push Not at hall
      have hHalf := committeeHonestHalf_iff.mp hFs s le_rfl
        ((show 4 * r.1.ΔAC * (s : Time) ≤ z by linarith only [hzs, hΔ]).trans hzH)
      have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
        have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
        change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
        rw [h, min_comm]
      have hfil : ((r.2.sel (.c1 s)).filter fun k =>
          ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon) = r.2.sel (.c1 s) :=
        Finset.filter_true_of_mem fun k hk => hall k hk
      rw [hfil, hcard] at hHalf
      have : 0 < min (Fintype.card V) ep.headSeats :=
        lt_min (Fintype.card_pos_iff.mpr ⟨v⟩) ep.headSeats_pos
      omega
    obtain ⟨a₁, j₁, ha₁, -, ha₁s⟩ := hcast kk hkk hkkH
    have ha₁t : r.2.cutTime (j₁ + 1) ≤ 4 * r.1.ΔAC * Q.slot := by
      have h1 := (emittedAt_time hv ha₁).2
      rw [ha₁s] at h1
      have h2 := hsucc s
      rw [← hQs] at h2
      change 4 * r.1.ΔAC * (Q.slot : Time) = 4 * r.1.ΔAC * (s : Time) + 4 * r.1.ΔAC at h2
      linarith only [h1, h2, hΔ]
    have hla₁ := habove a₁ j₁ ha₁ (by omega) ha₁t
    obtain ⟨avail, hAdm⟩ := hh.2.1
    have hgw : g ≤ slotStart r (Q.slot - 1) := hgs
    have hDomP : ∀ b ∈ (Reads.atCut r w i).node.fg.tree, b.root = l.target.root →
        (Reads.atCut r w i).node.fg.Anc (Reads.atCut r w i).node.fg.F b →
        ∀ y, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i w
          (4 * r.1.ΔAC * Q.slot)).node)) y l.target →
        AC.domain (Family.params (proposalRead ep r i w (4 * r.1.ΔAC * Q.slot)))
          (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * Q.slot)).node.ac)
          (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i w (4 * r.1.ΔAC * Q.slot)).node))
          (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i w
            (4 * r.1.ΔAC * Q.slot)).node)).tree y := by
      intro b hbS hbr hFb
      obtain ⟨hVT, hTop⟩ := lockLine_viable_of_ballot hh hnet hb hW hg le_rfl hQ hQs hQN hB hBs₀
        (by omega) hcasts hc hch (emittedAt_seated hv hc) (by omega) (by omega) hlc b hbS hbr hFb
      exact proposerDomain_of_viable hv hnc hAdm.2.2.1 hAdm.2.2.2 hnet hh.2.2 hQ.1 hpos hyi hcall
        hzi hgw ha₁ (by omega) hla₁ hVT hbr.symm hTop
    obtain ⟨hx, -, hDomL⟩ := proposerLockInputs_iff.mp
      (proposerLockInputs_of_carry_at hv hnc hnet hQ.1 hQs hyi hcall hzi hrs hgs hFs hcast hFB
        hShape hn hvn hts hl hlF habove hDomP)
    exact runExtends_of_proposerStatusCover hv hnc hQ.1 hpos hQH hcut
      (proposerStatusCover_of_casts hv hnc hnet hQ.1 hQs hyi hcall hzi hrs hgs hFs hcast hFB hShape
        hx (fun a j ha has hjt => habove a j ha (by omega) hjt) hDomL)
  · -- `R` strictly below `F`: through `F`
    obtain ⟨a, j, ha, has, hjt, Z, -, hFZ, hZr⟩ :=
      exists_seatTarget_above_F hv hnc hnet hQ.1 hQs hyi hcall hzi hrs hgs hFs hcast hFB hShape
    exact runExtends_proposal_of_below_finalized hv hnc hQ.1 hpos hQH hcut hR hRr hRF hne
      (habove a j ha has hjt) hFZ hZr

end Consensus.EpbsGoldilocks

end
