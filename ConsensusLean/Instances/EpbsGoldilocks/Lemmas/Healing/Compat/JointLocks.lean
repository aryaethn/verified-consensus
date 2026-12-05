module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastLocksLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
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

/-- **Named input: the first transfer's same-slot locks** (stock's `hm` at the first transfer,
Goldilocks/Lemmas/Growing/AC/Transfer.lean:170-196). Under the premises of `CastLockLine` at a
cast of the slot after the carried lock's, every lock of the pre-cast state `A` of the carried
lock's slot is refined-comparable with `⟨P, PENDING⟩`. -/
def FirstTransferLocks (r : (epbsSystem ep V).Run) (H : Nat) (z : Time)
    (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → a.slot = l.slot + 1 →
      HonestTargetsOnLineBefore r H P j →
      (∃ Q₀ : Lock → Nat → Prop, AttSourcedByLock r Q₀ H ∧
        ∀ l' n', n' ≤ j → Q₀ l' n' → RootsComparable r l'.target.root P.root) →
      HighAt r H P.root →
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

open Classical in
/-- **`CastLockLine` from the first transfer's same-slot locks.** For a lock family of slots at
least `σ`, under the committee bound from `σ`: a pre-cast lock of a slot above the carried
lock's is on `⟨P, PENDING⟩`'s line by `castLocks_comparable_from` from its own slot, whose
earlier honest ballots are above `P` (the prior-ballot premise, with `runExtends_pending_of_anc`);
a pre-cast lock of the carried lock's slot is a first-transfer lock (`FirstTransferLocks`). -/
theorem castLockLine_of_firstTransfer (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {σ H : Nat} {z : Time} {Q : Lock → Nat → Prop}
    (hF : CommitteeHonestHalf r σ) (hσ : ∀ l n, Q l n → σ ≤ l.slot)
    (hFT : FirstTransferLocks r H z Q) : CastLockLine r H z Q := by
  refine castLockLine_iff.mpr ?_
  intro l n hl P hP hPr a j ha hjz hlt hT hQ₀ hPh hprior hRH hRR q hq hqa hqh A hOwn hvot hlocks
    l' hl' hsl'
  rcases Nat.lt_or_ge l.slot l'.slot with hll | hll
  swap
  · exact hFT l n hl P hP hPr a j ha hjz (by omega) hT hQ₀ hPh hprior hRH hRR q hq hqa hqh A hOwn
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
    push_cast at this hlo hhor ⊢
    linarith

/-- **`JointCarryStep` from the cast cover and the first transfer's same-slot locks** of the
joint locks held by `z` (`jointCarryStep_of_castCover`, `castLockLine_of_firstTransfer`; the
joint locks have slot at least `σ`). -/
theorem jointCarryStep_of_firstTransfer (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {H σ : Nat} {g : Time}
    (hC : ∀ aR u z, DrainedAt ep r g aR u z → CommitteeHonestHalf r σ →
      g ≤ 4 * r.1.ΔAC * σ → CastCover r H z
        (fun l n => JointLock r σ l n ∧ n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z))
    (hFT : ∀ aR u z, DrainedAt ep r g aR u z → CommitteeHonestHalf r σ →
      g ≤ 4 * r.1.ΔAC * σ → FirstTransferLocks r H z
        (fun l n => JointLock r σ l n ∧ n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)) :
    JointCarryStep r H σ g :=
  jointCarryStep_of_castCover hv hnc hC fun aR u z hD hF hg =>
    castLockLine_of_firstTransfer hv hnc hF
      (fun l n h => by
        rcases jointLock_iff.mp h.1 with h' | ⟨-, -, -, -, -, -, -, -, -, -, -, -, h'⟩
        · obtain ⟨-, -, -, -, -, hs⟩ := honestFastLock_iff.mp h'
          exact hs
        · exact h')
      (hFT aR u z hD hF hg)

end Consensus.EpbsGoldilocks

end
