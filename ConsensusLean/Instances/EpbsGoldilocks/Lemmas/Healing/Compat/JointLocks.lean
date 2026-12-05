module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastLocksLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The pre-cast locks of a carry step are on the lock's line

`CastLockLine` (JointCarry.lean) for a lock family whose slots are at least `σ`, under the
committee bound from `σ`. Stock's `locks_compatibleU` (Goldilocks/Lemmas/AC/Steps/Unlock.lean:115)
takes two inputs at a slot-`(m + 1)` vote: the earlier honest votes of slot `m + 1` extend `B`
(`hearlier`), and the slot-`m` optimistic origins are compatible with `B` (`hm`). The same split
holds here, with `lo = a.slot − 1` the batch slot of the cast `a`:
* a pre-cast lock of a slot above the carried lock's slot is on the line by S4's
  `castLocks_comparable_from`, from that slot on, since every earlier honest ballot of a later
  slot than the carried lock is above its beacon (`LockCarryStep`'s prior-ballot premise);
* a pre-cast lock of the carried lock's own slot exists only at the first transfer
  (`a.slot = l.slot + 1`). Stock discharges its `hm` there by intersecting the optimistic
  quorum with the carried lock's counted signers (Goldilocks/Lemmas/Growing/AC/Transfer.lean:
  170-196); this is the named input `FirstTransferLocks`. An honest ballot of the carried lock's
  own slot need not be on its line (a faulty proposer can split the slot's honest votes), so the
  first transfer does not follow from the ballot-level line. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open FGProjection.RunCuts (HeldBlocks)

/-- **Named input: the first transfer's same-slot locks** (stock's `hm` at the first transfer,
Goldilocks/Lemmas/Growing/AC/Transfer.lean:170-196). Under the premises of `CastLockLine` at a
cast of the slot after the carried lock's, every lock of the pre-cast state `A` of the carried
lock's slot is refined-comparable with `⟨P, PENDING⟩`. -/
def FirstTransferLocks (r : (epbsSystem ep V).Run) (z : Time) (Q : Lock → Nat → Prop) :
    Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → a.slot = l.slot + 1 →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
      RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        r.2.point.HonestAt (r.2.key a.signer) q.time →
      ∀ A : State (Fintype.card V), (∀ u, (a, u) ∉ A.heads) →
        A.voted ≠ ((Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time : Int) →
        (∀ l ∈ A.locks,
          (∃ l₀ ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, l₀.slot = l.slot ∧
            l₀.fast = l.fast ∧ l₀.expiry = l.expiry ∧
            LocalExtends (Reads.atCut r (r.2.key a.signer) (j + 1)) l.target l₀.target) ∨
          ∃ q' ∈ Reads.talliesAt r (r.2.key a.signer) j, q'.slot = l.slot ∧
            (q'.kind = .optimistic → l.fast = true) ∧
            (∃ x, Compat.Confirms (Family.params (Reads.atCut r (r.2.key a.signer) j)) q' x ∧
              LocalExtends (Reads.atCut r (r.2.key a.signer) (j + 1)) l.target x) ∧
            (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree,
              eraseBlock D = eraseBlock B) ∧
            ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads) →
        ∀ l' ∈ A.locks, l'.slot = l.slot → NodesComparable r ⟨P.root, .pending⟩ l'.target

theorem firstTransferLocks_iff {z : Time} {Q : Lock → Nat → Prop} :
    FirstTransferLocks r z Q ↔
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → a.slot = l.slot + 1 →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
      RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        r.2.point.HonestAt (r.2.key a.signer) q.time →
      ∀ A : State (Fintype.card V), (∀ u, (a, u) ∉ A.heads) →
        A.voted ≠ ((Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time : Int) →
        (∀ l ∈ A.locks,
          (∃ l₀ ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, l₀.slot = l.slot ∧
            l₀.fast = l.fast ∧ l₀.expiry = l.expiry ∧
            LocalExtends (Reads.atCut r (r.2.key a.signer) (j + 1)) l.target l₀.target) ∨
          ∃ q' ∈ Reads.talliesAt r (r.2.key a.signer) j, q'.slot = l.slot ∧
            (q'.kind = .optimistic → l.fast = true) ∧
            (∃ x, Compat.Confirms (Family.params (Reads.atCut r (r.2.key a.signer) j)) q' x ∧
              LocalExtends (Reads.atCut r (r.2.key a.signer) (j + 1)) l.target x) ∧
            (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree,
              eraseBlock D = eraseBlock B) ∧
            ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads) →
        ∀ l' ∈ A.locks, l'.slot = l.slot → NodesComparable r ⟨P.root, .pending⟩ l'.target :=
  Iff.rfl

open Classical in
/-- **`CastLockLine` from the first transfer's same-slot locks.** For a lock family of slots at
least `σ`, under the committee bound from `σ`: a pre-cast lock of a slot above the carried
lock's is on `⟨P, PENDING⟩`'s line by `castLocks_comparable_from` from its own slot, whose
earlier honest ballots are above `P` (the prior-ballot premise, with `runExtends_pending_of_anc`);
a pre-cast lock of the carried lock's slot is a first-transfer lock (`FirstTransferLocks`). -/
theorem castLockLine_of_firstTransfer (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {σ : Nat} {z : Time} {Q : Lock → Nat → Prop}
    (hF : CommitteeHonestHalf r σ) (hσ : ∀ l n, Q l n → σ ≤ l.slot)
    (hFT : FirstTransferLocks r z Q) : CastLockLine r z Q := by
  refine castLockLine_iff.mpr ?_
  intro l n hl P hP hPr a j ha hjz hlt hlinesQ hprior hRH hRR q hq hqa hqh A hOwn hvot hlocks
    l' hl' hsl'
  rcases Nat.lt_or_ge l.slot l'.slot with hll | hll
  swap
  · exact hFT l n hl P hP hPr a j ha hjz (by omega) hlinesQ hprior hRH hRR q hq hqa hqh A hOwn
      hvot hlocks l' hl' (by omega)
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hjl := emittedAt_lt_length hv ha
  obtain ⟨e, he, het⟩ := cast_event r hv hq hqa
  have hcut : r.2.cutTime (j + 1) = q.time := by
    simpa only [Model.Run.cutTime, he] using het
  have hvh : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := hcut ▸ hqh
  have hCB := honestChildBinds hv hnc
  obtain ⟨-, hct, hlo, -⟩ := head_cast_sends hv hq hqa
  have hhor : evtTime r j ≤ r.2.horizon := by
    rw [Family.evtTime_of he]
    exact ((show r.2.ExecutionValid from hv).in_horizon e (List.mem_of_getElem? he)).2
  obtain ⟨-, -, -, hs, -⟩ := walkInput_of_head_cast_locks r hv hq hqa
  have hσl := hσ l n hl
  refine castLocks_comparable_from hv hnc (lo := a.slot - 1) (m := l'.slot) (by omega)
    (committeeHonestHalf_iff.mpr fun s hs' => committeeHonestHalf_iff.mp hF s (by omega))
    hjl hvh hq hqa (by omega) (emitted_signer_key hv hq hqa) ?_ ?_ hlocks hOwn l' hl' le_rfl
  · intro b jc hjc hb _ _ hbs
    obtain ⟨R, hR, hRr, T, hT', hTr, hRT⟩ :=
      ballotAbove_iff.mp (hprior b jc hjc hb (by omega))
    have h := runExtends_pending_of_anc hCB hR hRT b.target.status
    rw [hRr, ← hPr, hTr] at h
    exact nodesComparable_iff.mpr (Or.inl h)
  · intro q' hq' hk hm
    have hq'l := optimistic_slot_le_cast hv hq hqa hq' hk
    rw [← hs] at hq'l
    refine committeeHonestHalf_iff.mp hF q'.slot (by omega) ?_
    have hle : ((q'.slot : Nat) : Int) ≤ ((a.slot : Nat) : Int) := by exact_mod_cast hq'l
    have := mul_le_mul_of_nonneg_left hle (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
    linarith

/-! ### The cast cover of the joint locks -/

/-- **A joint lock's beacon is held honestly by its slot's voting deadline**: the lock's counted
honest ballot (`countedBallot_joint`) is cast by `ts(l.slot) + Δ`, and its voter's store after
the event holds the ballot's target (`emitted_target_held`) and so the beacon below it. -/
theorem jointLock_held_early (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {σ : Nat} (hF : CommitteeHonestHalf r σ)
    {l : Lock} {n : Nat} (hl : JointLock r σ l n) {P : Beacon (Fintype.card V)}
    (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root) :
    ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      P ∈ (Reads.atCut r x i).node.fg.tree ∧
      r.2.cutTime i ≤ 4 * r.1.ΔAC * l.slot + r.1.ΔAC := by
  have hcoh := heldBlocks_coherent hv hnc
  obtain ⟨a, j', -, ha, has, hab, -⟩ := countedBallot_joint hv hF hl
  obtain ⟨q, hq, hqe, hqh⟩ := emittedAt_iff.mp ha
  obtain ⟨T', hT', hT'r⟩ := emitted_target_held hv hq hqe
  obtain ⟨e, hev, het⟩ := cast_event r hv hq hqe
  have hcut : r.2.cutTime (j' + 1) = q.time := by
    simpa only [Model.Run.cutTime, hev] using het
  obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp hab
  have hsubH := honestBlocks_subset_held (r := r)
  obtain rfl : R = P := hcoh.1 (hsubH hR) (hsubH hP) (hRr.trans hPr.symm)
  obtain rfl : T = T' := hcoh.1 (hsubH hT)
    (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hT'⟩) (hTr.trans hT'r.symm)
  have hanc := store_anc_of_held_anc hcoh (hRT.mono hsubH) hT'
  refine ⟨_, j' + 1, emittedAt_lt_length hv ha, hcut ▸ hqh, ?_, ?_⟩
  · by_cases hRT' : R = T
    · exact hRT' ▸ hT'
    · exact (Goldilocks.Anc.mem hanc hRT').1
  · have := (emittedAt_time hv ha).2
    rwa [has] at this

/-- **Named input: the attestation rows at the cast** (the row premise of `castWalkDomain_iff`,
from row provenance). Under the line facts of `LockCarryStep` at a cast store above the
finalized block that holds `P` above its finalized block, the honest high attestations of the
store's blocks are sourced by locks of a counted family whose lines are comparable with `P` up to
the cast, each of a slot at most the cast's, and of a slot below the cast's unless its target is
below `P` or below a cast-slot block above `P`. -/
def CastRowSources (r : (epbsSystem ep V).Run) (g z : Time) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      HonestTargetsOnLineBefore r (resetHeight r g) P j →
      (∃ Q₀ : Lock → Nat → Prop, AttSourcedByLock r Q₀ (resetHeight r g) ∧
        CountedHonest r Q₀ ∧
        ∀ l' n', n' ≤ j → Q₀ l' n' → RootsComparable r l'.target.root P.root) →
      HighAt r (resetHeight r g) P.root →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        r.2.point.HonestAt (r.2.key a.signer) q.time →
      ∀ st : Goldilocks.Store (Family.params (Reads.atCut r (r.2.key a.signer) (j + 1))).toParams
          (Header (Fintype.card V)),
        st.Reachable
          (epbsAC (Family.params (Reads.atCut r (r.2.key a.signer) (j + 1)))).genesisPayload →
        q.frame = eraseFrame st.toFrame →
        (Reads.atCut r (r.2.key a.signer) j).node.fg.tree ⊆ st.tree →
        st.tree ⊆ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree →
        P ∈ st.tree → st.Anc st.F P → ¬ Goldilocks.Anc (HonestBlocks r) P st.F →
        ∃ Q₀ : Lock → Nat → Prop, CountedBefore r Q₀ ∧
          (∀ Y ∈ st.tree, ∀ att ∈ Y.fgPayload,
            r.2.point.HonestAt (r.2.key att.val) r.2.horizon → resetHeight r g < att.h →
            ∃ l' n', n' ≤ j ∧ Q₀ l' n' ∧ l'.slot ≤ a.slot ∧
              (l'.slot < a.slot ∨ ∃ T ∈ st.tree, T.root = att.T ∧ (st.Anc T P ∨
                ∃ W ∈ st.tree, W.slot = a.slot ∧ st.Anc T W ∧ st.Anc P W)) ∧
              ∃ T ∈ HeldBlocks r, T.root = att.T ∧
                ∃ L ∈ HeldBlocks r, L.root = l'.target.root ∧
                  Goldilocks.Anc (HeldBlocks r) T L) ∧
          ∀ l' n', n' ≤ j → Q₀ l' n' → RootsComparable r l'.target.root P.root

theorem castRowSources_iff {g z : Time} {Q : Lock → Nat → Prop} :
    CastRowSources r g z Q ↔
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      HonestTargetsOnLineBefore r (resetHeight r g) P j →
      (∃ Q₀ : Lock → Nat → Prop, AttSourcedByLock r Q₀ (resetHeight r g) ∧
        CountedHonest r Q₀ ∧
        ∀ l' n', n' ≤ j → Q₀ l' n' → RootsComparable r l'.target.root P.root) →
      HighAt r (resetHeight r g) P.root →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        r.2.point.HonestAt (r.2.key a.signer) q.time →
      ∀ st : Goldilocks.Store (Family.params (Reads.atCut r (r.2.key a.signer) (j + 1))).toParams
          (Header (Fintype.card V)),
        st.Reachable
          (epbsAC (Family.params (Reads.atCut r (r.2.key a.signer) (j + 1)))).genesisPayload →
        q.frame = eraseFrame st.toFrame →
        (Reads.atCut r (r.2.key a.signer) j).node.fg.tree ⊆ st.tree →
        st.tree ⊆ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree →
        P ∈ st.tree → st.Anc st.F P → ¬ Goldilocks.Anc (HonestBlocks r) P st.F →
        ∃ Q₀ : Lock → Nat → Prop, CountedBefore r Q₀ ∧
          (∀ Y ∈ st.tree, ∀ att ∈ Y.fgPayload,
            r.2.point.HonestAt (r.2.key att.val) r.2.horizon → resetHeight r g < att.h →
            ∃ l' n', n' ≤ j ∧ Q₀ l' n' ∧ l'.slot ≤ a.slot ∧
              (l'.slot < a.slot ∨ ∃ T ∈ st.tree, T.root = att.T ∧ (st.Anc T P ∨
                ∃ W ∈ st.tree, W.slot = a.slot ∧ st.Anc T W ∧ st.Anc P W)) ∧
              ∃ T ∈ HeldBlocks r, T.root = att.T ∧
                ∃ L ∈ HeldBlocks r, L.root = l'.target.root ∧
                  Goldilocks.Anc (HeldBlocks r) T L) ∧
          ∀ l' n', n' ≤ j → Q₀ l' n' → RootsComparable r l'.target.root P.root :=
  Iff.rfl

/-- **`CastCover` for the high joint locks held by `z`** in a drained run, with `σ = slot(g) + 3`
and the committee bound from `σ`: the voter cover at the erased `P` is C-AC's `CastVoterCover`;
the walk domain contains `P`'s line by `castWalkDomain_of_drained`, with `P` held honestly by its
lock's slot deadline (`jointLock_held_early`) and the attestation rows (`CastRowSources`), whose
line facts come from the high attestation sources (`attSourcedByLock_high`,
`countedHonest_high`) and the lines of the high locks up to the cast. -/
theorem castCover_of_voterCover (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hVC : CastVoterCover r ((g / (4 * r.1.ΔAC)).toNat + 3) g z)
    (hRows : CastRowSources r g z (fun l n =>
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
        n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)) :
    CastCover r z (fun l n => HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
      n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z) := by
  refine castCover_iff.mpr ?_
  intro l n hl P hP hPr a j ha hjz hlt hlinesQ hprior hRH hRR q hq hqa hqh A hA st hst hf hlo
    hhi hPst hFP hnPF
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hg : g ≤ 4 * r.1.ΔAC * ((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) := g_le_floor g _ (by linarith)
  have hJ := (highLock_iff.mp hl.1).1
  have hσl := jointLock_slot_ge hJ
  have hga : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) := by
    have hle : (((g / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Int) ≤ ((a.slot - 1 : Nat) : Int) := by
      exact_mod_cast (by omega)
    have := mul_le_mul_of_nonneg_left hle (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
    linarith
  have hjl := emittedAt_lt_length hv ha
  have hA₀ :=
    attSourcedByLock_high hv hnc (resetCut_le_horizon hD) (highSourceFloor_of hv hnc hD hF)
  have hlines : ∀ l' n', n' ≤ j →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l' n' →
      RootsComparable r l'.target.root P.root :=
    fun l' n' hn' h => hlinesQ l' n' hn' ⟨h, by omega,
      (cutTime_le hv (by omega) (by omega)).trans hjz⟩
  have hT := honestTargetsOnLineBefore_of_lines (heldBlocks_coherent hv hnc) hA₀ hlines
  have hPh : HighAt r (resetHeight r g) P.root := hPr ▸ (highLock_iff.mp hl.1).2
  obtain ⟨-, -, -, -, -, -, -, hAnch⟩ := castFrame_facts hv hq hqa
  have hb : eraseBlock P ∈ q.frame.tree := by rw [hf]; exact ⟨P, ⟨hPst, hFP⟩, rfl⟩
  have hFb := hAnch ⟨(eraseBlock P).root, .pending⟩ ⟨_, hb, rfl⟩
  refine ⟨castVoterCover_iff.mp hVC aR u hD hF hg l n hJ hl.2.1 hl.2.2 P hP hPr a j ha hjz hlt
    hprior hRH hRR q hq hqa hqh A hA (eraseBlock P) hb rfl hFb, ?_⟩
  exact castWalkDomain_iff.mp (castWalkDomain_of_drained hv hnc) aR u hD a j ha hjz hga q hq hqa
    hqh A hA st hst hf hlo hhi P hP hPst hFP hnPF
    ⟨l.slot, hlt, jointLock_held_early hv hnc hF hJ hP hPr⟩ hPh
    (hRows l n hl P hP hPr a j ha hjz hlt hT ⟨_, hA₀, countedHonest_high hv hF, hlines⟩ hPh q hq
      hqa hqh st hst hf hlo hhi hPst hFP hnPF)
    hT

/-- **`JointCarryStep` from the voter cover, the attestation rows and the first transfer's
same-slot locks** (`lockCarryCore_of_castCover`): FG at the cast from the high attestation sources
(`fgAtCast_of_sources`, with the drain's fault bound), the cast cover from
`castCover_of_voterCover`, and the pre-cast locks from `castLockLine_of_firstTransfer`. -/
theorem jointCarryStep_of_voterCover (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g : Time}
    (hVC : ∀ z, CastVoterCover r ((g / (4 * r.1.ΔAC)).toNat + 3) g z)
    (hRows : ∀ aR u z, DrainedAt ep r g aR u z →
      CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3) → CastRowSources r g z
        (fun l n => HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
          n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z))
    (hFT : ∀ aR u z, DrainedAt ep r g aR u z →
      CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3) → FirstTransferLocks r z
        (fun l n => HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
          n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)) :
    JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g :=
  jointCarryStep_iff.mpr fun aR u z hD hF _ =>
    lockCarryCore_of_castCover hv hnc
      (fgAtCast_of_sources hv hnc hD.2.2.1.2.1.1
        (attSourcedByLock_high hv hnc (resetCut_le_horizon hD) (highSourceFloor_of hv hnc hD hF))
        (fun _ _ h hn hz => ⟨h, hn, hz⟩) (fun _ _ hl => (highLock_iff.mp hl.1).2))
      (castCover_of_voterCover hv hnc hD hF (hVC z) (hRows aR u z hD hF))
      (castLockLine_of_firstTransfer hv hnc hF
        (fun _ _ h => jointLock_slot_ge (highLock_iff.mp h.1).1) (hFT aR u z hD hF))

/-- **`JointCarryStep` from the attestation rows and the first transfer's same-slot locks**
(`jointCarryStep_of_voterCover` with C-AC's `castVoterCover_holds`). -/
theorem jointCarryStep_of_rows (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g : Time}
    (hRows : ∀ aR u z, DrainedAt ep r g aR u z →
      CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3) → CastRowSources r g z
        (fun l n => HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
          n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z))
    (hFT : ∀ aR u z, DrainedAt ep r g aR u z →
      CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3) → FirstTransferLocks r z
        (fun l n => HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
          n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)) :
    JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g :=
  jointCarryStep_of_voterCover hv hnc (fun _ => castVoterCover_holds hv hnc) hRows hFT

end Consensus.EpbsGoldilocks

end
