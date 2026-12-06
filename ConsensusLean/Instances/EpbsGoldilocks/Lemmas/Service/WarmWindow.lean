module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.WarmStatusStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OlderFastStatusWindow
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

/-! # Older fast locks carried to a warm proposal, without a seed

`OlderFastStatusCarry r Q` at an honest proposal `Q` of a frame window with `s₀ + 2k ≤ Q.slot`, as
in the seeded `olderFastStatusCarry_of_window`, the seed's floor `B.slot` replaced by `s₀ + k`: a
fast lock live at `Q` has slot at least `Q.slot − k ≥ s₀ + k`. The written-lock induction's inputs
at that floor are named (`hI1`–`hI4`, `hSD`), as are the proposer-specific facts the seed gave:
its call's finalized block below the previous slot's honest HEAD targets (`ProposerFloorPrev`),
comparable with an older live fast lock's target (`ProposerLockComparable`), and that lock's line
in the proposer's viable frame (`OlderWindowLockLine`). -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input (`hFB`): the proposer's finalized block is below the previous slot's honest HEAD
targets.** At the proposal `Q` (event `i`), the finalized block of the proposer's store at the cut
before the event is below the block of every horizon-honest HEAD target of slot `Q.slot − 1`. -/
def ProposerFloorPrev (r : (epbsSystem ep V).Run) (i : Nat) (Q : Beacon (Fintype.card V)) :
    Prop :=
  ∀ a j, EmittedAt r a j → a.slot + 1 = Q.slot →
    r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
    ∀ D ∈ HonestBlocks r, D.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F D

theorem proposerFloorPrev_iff {i : Nat} {Q : Beacon (Fintype.card V)} :
    ProposerFloorPrev r i Q ↔ ∀ a j, EmittedAt r a j → a.slot + 1 = Q.slot →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ D ∈ HonestBlocks r, D.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F D :=
  Iff.rfl

/-- **Named input: an older live fast lock's target is comparable with the proposer's finalized
block.** For a fast lock of slot in `[Q.slot − k, Q.slot − 2]` held at an honest cut before
`ts(Q)`, the block of its target and the proposer's finalized block are comparable. -/
def ProposerLockComparable (r : (epbsSystem ep V).Run) (i : Nat) (Q : Beacon (Fintype.card V)) :
    Prop :=
  ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
    r.2.cutTime n < slotStart r Q.slot →
    ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true → Q.slot - ep.k ≤ l.slot →
      l.slot + 2 ≤ Q.slot → ∀ R ∈ HonestBlocks r, R.root = l.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F R ∨
          Goldilocks.Anc (HonestBlocks r) R (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F

theorem proposerLockComparable_iff {i : Nat} {Q : Beacon (Fintype.card V)} :
    ProposerLockComparable r i Q ↔ ∀ v n, n ≤ r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime n) → r.2.cutTime n < slotStart r Q.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true → Q.slot - ep.k ≤ l.slot →
        l.slot + 2 ≤ Q.slot → ∀ R ∈ HonestBlocks r, R.root = l.target.root →
          Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F R ∨
            Goldilocks.Anc (HonestBlocks r) R (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F :=
  Iff.rfl

/-- **Named input: an older live fast lock's line is in the proposer's viable frame** (the
older-slot form of `WindowLockLine`). For such a lock, every block `R` of its target's root held
above the proposer's finalized block is in the viable tree of the proposer's read frame, and for a
FULL or EMPTY target it is a viable head or has a viable-tree child binding the status. -/
def OlderWindowLockLine (r : (epbsSystem ep V).Run) (i : Nat) (Q : Beacon (Fintype.card V)) :
    Prop :=
  ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
    r.2.cutTime n < slotStart r Q.slot →
    ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true → Q.slot - ep.k ≤ l.slot →
      l.slot + 2 ≤ Q.slot →
      ∀ R ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.fg.tree, R.root = l.target.root →
        (Reads.atCut r (r.2.key Q.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F R →
        let Φ := eraseFrame (Goldilocks.Node.frame
          (proposalRead ep r i (r.2.key Q.proposer) (4 * r.1.ΔAC * Q.slot)).node)
        eraseBlock R ∈ Φ.viableTree Φ.tree ∧ (l.target.status ≠ .pending →
          eraseBlock R ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree,
            ChildBinds (eraseBlock R) C l.target.status)

theorem olderWindowLockLine_iff {i : Nat} {Q : Beacon (Fintype.card V)} :
    OlderWindowLockLine r i Q ↔ ∀ v n, n ≤ r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime n) → r.2.cutTime n < slotStart r Q.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true → Q.slot - ep.k ≤ l.slot →
        l.slot + 2 ≤ Q.slot →
        ∀ R ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.fg.tree, R.root = l.target.root →
          (Reads.atCut r (r.2.key Q.proposer) i).node.fg.Anc
            (Reads.atCut r (r.2.key Q.proposer) i).node.fg.F R →
          let Φ := eraseFrame (Goldilocks.Node.frame
            (proposalRead ep r i (r.2.key Q.proposer) (4 * r.1.ΔAC * Q.slot)).node)
          eraseBlock R ∈ Φ.viableTree Φ.tree ∧ (l.target.status ≠ .pending →
            eraseBlock R ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree,
              ChildBinds (eraseBlock R) C l.target.status) :=
  Iff.rfl

open Goldilocks Classical in
/-- **The status of an older fast lock is carried to a warm honest proposal, without a seed**
(`OlderFastStatusCarry r Q`), given the written-lock induction's inputs at floor `s₀ + k` and the
proposer-specific named inputs. -/
theorem olderFastStatusCarry_of_window_warm {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hI1 : ConfWalkDomainPending r (slotStart r N + 2 * r.1.ΔAC)
      (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC)))
    (hI2 : ConfAnchorPendingNode r (slotStart r N + 2 * r.1.ΔAC)
      (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC)))
    (hI3 : StatusFinalCase r (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC))
    (hI4 : StatusAnchorInputIH r (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC))
    (hSD : StatusDomainInput r (WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC))
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQN : Q.slot ≤ N)
    (hwarm : s₀ + 2 * ep.k ≤ Q.slot) (hFB : ProposerFloorPrev r i Q)
    (hCmp : ProposerLockComparable r i Q) (hLine : OlderWindowLockLine r i Q) :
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
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hkp : (Family.params (Reads.atCut r v n)).k = ep.k := rfl
  rw [hkp] at hk
  -- the floor `σ = s₀ + k`
  have hσ1 : 1 ≤ s₀ + ep.k := by omega
  have hgσ : g ≤ 4 * r.1.ΔAC * (s₀ + ep.k - 1 : Nat) := by
    have h1 := hmono (show s₀ ≤ s₀ + ep.k - 1 by omega)
    have := le_max_left g 0
    change g ≤ slotStart r (s₀ + ep.k - 1)
    linarith
  have hgσ' : g ≤ 4 * r.1.ΔAC * (s₀ + ep.k) :=
    hgσ.trans (hmono (show s₀ + ep.k - 1 ≤ s₀ + ep.k by omega))
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  have hCH := committeeHonestHalf_of_healthy_gst hv hh.2.2 hgσ'
  have hzH : z ≤ r.2.horizon := hb
  have hmargin := horizon_faults_below_intersection hh.2.2.2.1.1
  have hCz : slotStart r Q.slot ≤ z := by
    have := hmono hQN; linarith only [this, hΔ]
  have hσl : s₀ + ep.k ≤ l.slot := by omega
  -- the combined carry of the written locks of floor `s₀ + k`
  have hFG := fgAtCast_writtenAny hv hnc hW hh.1 hmargin hnet hzH hh.2.2 hCH hσ1 hgσ
    (hmono (show s₀ ≤ s₀ + ep.k by omega)) le_rfl
  have hSt := statusCarryStepIH_writtenAny_warm hh hnet hzH hCH hσ1 hgσ hI3 hSD hI4
  have hcarry := runExtends_writtenAnyIH hv hnc hnet hzH hh.2.2 hCH hσ1 hgσ hFG hI1 hI2 hSt
  obtain ⟨v₀, k₀, q₀, x₀, hW₀, hko₀, hfw₀⟩ := lock_writer_atCut_fast hv hn hvn hl
  have hlW : WrittenAny r (s₀ + ep.k) z l n :=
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
  have hgs : g ≤ 4 * r.1.ΔAC * s := hgσ'.trans (hmono (show s₀ + ep.k ≤ s by omega))
  have hrs : ∀ k ≤ i, RestartAt r w k → evtTime r k ≤ 4 * r.1.ΔAC * s := by
    intro k _ hk'
    obtain ⟨t, ht'⟩ := Family.restart_event hv hk'
    rw [Family.evtTime_of ht']
    have h1 := restart_event_le_gst_of_healthy hv hh.2.2 (List.mem_of_getElem? ht')
    have h2 := hmono (show s₀ + ep.k ≤ s by omega)
    have h3 := hmono (show s₀ ≤ s₀ + ep.k by omega)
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
    (hgσ.trans (hmono (show s₀ + ep.k - 1 ≤ s - 1 by omega))) hzs
  have hFB : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ D ∈ HonestBlocks r, D.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r w i).node.fg.F D :=
    fun a j ha has hah D hD hDr => proposerFloorPrev_iff.mp hFB a j ha (by omega) hah D hD hDr
  have hShape : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ D ∈ HonestBlocks r, D.root = a.target.root →
        D.slot ≤ a.slot ∧ (D.slot = a.slot → a.target.status = .pending) :=
    fun a j ha _ _ D hD hDr =>
      honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) a j ha D hD hDr
  have hzi : evtTime r i ≤ z := hihi
  -- `R` and the proposer's finalized block `F` are below the counted ballot's target block
  have hsplit : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r w i).node.fg.F R ∨
      (Goldilocks.Anc (HonestBlocks r) R (Reads.atCut r w i).node.fg.F ∧
        R ≠ (Reads.atCut r w i).node.fg.F) := by
    rcases proposerLockComparable_iff.mp hCmp v n hn hvn hts l hl hf hk h2 R hR hRr with h | h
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
      obtain ⟨hVT, hTop⟩ := olderWindowLockLine_iff.mp hLine v n hn hvn hts l hl hf hk h2 b hbS
        hbr hFb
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
