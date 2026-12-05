module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun

/-! # Counted provenance of every source lock (`RefinedCountedBefore` for `SourceLock`)

`refinedCountedBefore_of_run` covers the fast (joint) locks: their writers count a committee
quorum, which the committee fault bound makes contain an honest ballot. A slow lock is written by
`AC.regular` (Spec/AC.lean:243-262) below a regular confirmation, a majority of the read's
participants, not of the committee: an honest supporter needs every honest awake ballot of the
slot in the read and an honest majority of the awake committee, as stock's clean results do
(Goldilocks/Lemmas/Growing/Obligations/Healthy/CurrentSources.lean:126-150, `ResultAt` covers).
That synchrony fact is the named input `RegularCounted`; from it every source lock, fast or slow,
has counted refined provenance. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: an honest regular read after the GST has an honest supporter.** A regular
read of slot `s ≥ 1` by a node honest after the read, whose voters joined after `g` and whose
relay deadline is by `z`, and whose reader's finalized block is below every honest slot-`s` target,
holds in its support a ballot of slot `s` above its confirmation, emitted by an honest node at an
event no later than the read. Discharged from `HonestReadMajority` (`regularCounted_of_majority`).
-/
def RegularCounted (r : (epbsSystem ep V).Run) (g z : Time) : Prop :=
  ∀ v i q s x, RegularRead r v i q s x → 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
    4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
    (∀ a j, EmittedAt r a j → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (i + 1)).node.fg.F B) →
    ∃ a j, j ≤ i ∧ a ∈ q.heads.support ∧ EmittedAt r a j ∧ a.slot = s ∧
      Extends q.frame x a.target

theorem regularCounted_iff {g z : Time} : RegularCounted r g z ↔
    ∀ v i q s x, RegularRead r v i q s x → 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
      (∀ a j, EmittedAt r a j → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (i + 1)).node.fg.F B) →
      ∃ a j, j ≤ i ∧ a ∈ q.heads.support ∧ EmittedAt r a j ∧ a.slot = s ∧
        Extends q.frame x a.target := Iff.rfl

/-- **A strict majority of seats meets a majority score**: a set `H` of more than half the
participants and a score of more than half the participants share a seat, whose single held
ballot is resolved and counted for `p`. -/
theorem majority_meets_score {n : Nat} {α : Type} (Q : Declaration n α) (p : α → Prop)
    (H : Finset (Fin n)) (hH : H ⊆ Q.participants) (hHc : Q.participants.card < 2 * H.card)
    (hQ : Q.participants.card < 2 * Q.score p) :
    ∃ k ∈ H, ∃ v ∈ Q.held, v.signer = k ∧ v ∈ Q.support ∧ p v.target := by
  classical
  unfold Declaration.score at hQ
  set B := Q.participants.filter fun i =>
    let own := Q.held.filter fun v => v.signer = i
    if 1 < own.card then false = true else ∃ v ∈ own, v ∈ Q.support ∧ p v.target with hB
  by_cases hHB : ∃ k, k ∈ H ∧ k ∈ B
  · obtain ⟨k, hkH, hkB⟩ := hHB
    obtain ⟨-, hk⟩ := Finset.mem_filter.mp hkB
    dsimp only at hk
    split_ifs at hk with hc
    obtain ⟨v, hv, hvs, hvp⟩ := hk
    obtain ⟨hvh, hvk⟩ := Finset.mem_filter.mp hv
    exact ⟨k, hkH, v, hvh, hvk, hvs, hvp⟩
  · exfalso
    have hdisj : Disjoint H B := Finset.disjoint_left.mpr fun i hi hj => hHB ⟨i, hi, hj⟩
    have hsub : H ∪ B ⊆ Q.participants :=
      Finset.union_subset hH (Finset.filter_subset _ _)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at h1
    have hB' : Q.participants.card < 2 * B.card := hQ
    omega

/-- **`RegularCounted` from `HonestReadMajority`**: the honest majority of the read meets its
confirmation's majority in a seat whose single held ballot is an honest emission. -/
theorem regularCounted_of_majority (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hM : HonestReadMajority r g z) :
    RegularCounted r g z := by
  rw [regularCounted_iff]
  intro v i q s x hR hs1 hg hz hFB
  obtain ⟨hi, hvi, hq, hk, hqs, hconf⟩ := regularRead_iff.mp hR
  obtain ⟨H, hH, hHc, hHa⟩ := honestReadMajority_iff.mp hM v i q s hi hvi hq hk hqs hs1 hg hz hFB
    fun a j ha _ => honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) a j ha
  have hmaj : q.heads.participants.card < 2 * q.heads.score (Extends q.frame x) :=
    (Confirmation.deepest_spec hconf).1.2
  obtain ⟨k, hkH, w, hw, hwk, hws, hwx⟩ := majority_meets_score q.heads _ H hH hHc hmaj
  obtain ⟨a, ha, hak, has, hsup, huniq, j, hj, hem⟩ := hHa k hkH
  obtain rfl := (huniq w hw hwk).symm
  exact ⟨a, j, hj, hws, hem, has, hwx⟩

/-- **Every source lock has counted refined provenance**: the joint locks by the committee fault
bound, the slow ones by `RegularCounted` at their writing read. -/
theorem refinedCountedBefore_sourceLock (hv : (epbsSystem ep V).Valid r) {σ : Nat}
    (hF : CommitteeHonestHalf r σ) {g z : Time} (hRC : RegularCounted r g z)
    (hg : ∀ l n, SourceLock r σ l n → 1 ≤ l.slot ∧ g ≤ 4 * r.1.ΔAC * (l.slot - 1 : Nat))
    (hz : ∀ l n, SourceLock r σ l n → 4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z)
    (hFB : ∀ l n, SourceLock r σ l n → ∀ w j, r.2.point.HonestAt w (r.2.cutTime (j + 1)) →
      ∀ a j', EmittedAt r a j' → a.slot = l.slot → ∀ B ∈ HonestBlocks r,
        B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r w (j + 1)).node.fg.F B) :
    RefinedCountedBefore r (SourceLock r σ) := by
  rw [refinedCountedBefore_iff]
  intro l n h
  by_cases hf : l.fast = true
  · exact refinedCountedBefore_iff.mp (refinedCountedBefore_of_run hv hF) l n (h.joint_of_fast hf)
  rcases sourceLock_iff.mp h with hj | ⟨hn, v, hvn, hl, -⟩
  · exact refinedCountedBefore_iff.mp (refinedCountedBefore_of_run hv hF) l n hj
  have hsub := store_subset_honestBlocks hv hn hvn
  obtain ⟨R, hR, hRr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v n)).2.2.1 l hl
  obtain ⟨w, j, q, x, hW, hko⟩ := lock_writer_atCut hv hn hvn hl
  obtain ⟨hjn, hj, hwj, hq, hqs, -, hc, hx⟩ := writtenBy_iff.mp hW
  have hreg : RegularRead r w j q l.slot x := by
    rcases Compat.confirms_iff.mp hc with ⟨hk, hconf⟩ | ⟨hk, -⟩
    · exact regularRead_iff.mpr ⟨hj, hwj, hq, hk, hqs, hqs ▸ hconf⟩
    · exact (hf (hko hk)).elim
  obtain ⟨a, j', hj'j, -, ha, has, hxa⟩ := hRC w j q l.slot x hreg (hg l n h).1 (hg l n h).2
    (hz l n h) (hFB l n h w j hwj)
  exact ⟨⟨R, hsub hR, hRr⟩, a, j', by omega, ha, has,
    runExtends_trans hx (runExtends_of_tally hv hj hwj hq hxa)⟩

/-- **The high source family**: source locks whose target names a block above height `H` in
some store, as `HighLock` restricts the joint locks. The status carry (`StatusCarried`) is stated
over it: finality may skip a low FULL or EMPTY source (withheld finality), but not a high one,
whose finalized blocks are above honest high fast-lock targets. Stock restricts its sources the
same way (high origins above the reset height). -/
def HighSourceLock (r : (epbsSystem ep V).Run) (σ H : Nat) (l : Lock) (n : Nat) : Prop :=
  SourceLock r σ l n ∧ HighAt r H l.target.root

theorem highSourceLock_iff {σ H : Nat} {l : Lock} {n : Nat} : HighSourceLock r σ H l n ↔
    SourceLock r σ l n ∧ HighAt r H l.target.root := Iff.rfl

/-- A high joint lock is a high source lock. -/
theorem HighLock.highSource {σ H : Nat} {l : Lock} {n : Nat} (h : HighLock r σ H l n) :
    HighSourceLock r σ H l n :=
  highSourceLock_iff.mpr ⟨sourceLock_iff.mpr (Or.inl (highLock_iff.mp h).1), (highLock_iff.mp h).2⟩

/-- **Every high source lock has counted refined provenance** (`refinedCountedBefore_sourceLock`,
restricted). -/
theorem refinedCountedBefore_highSourceLock (hv : (epbsSystem ep V).Valid r) {σ H : Nat}
    (hF : CommitteeHonestHalf r σ) {g z : Time} (hRC : RegularCounted r g z)
    (hg : ∀ l n, SourceLock r σ l n → 1 ≤ l.slot ∧ g ≤ 4 * r.1.ΔAC * (l.slot - 1 : Nat))
    (hz : ∀ l n, SourceLock r σ l n → 4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z)
    (hFB : ∀ l n, SourceLock r σ l n → ∀ w j, r.2.point.HonestAt w (r.2.cutTime (j + 1)) →
      ∀ a j', EmittedAt r a j' → a.slot = l.slot → ∀ B ∈ HonestBlocks r,
        B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r w (j + 1)).node.fg.F B) :
    RefinedCountedBefore r (HighSourceLock r σ H) :=
  refinedCountedBefore_iff.mpr fun l n h => refinedCountedBefore_iff.mp
    (refinedCountedBefore_sourceLock hv hF hRC hg hz hFB) l n (highSourceLock_iff.mp h).1

/-- **High source locks of one slot are comparable at the refined level**
(`sourceLocks_sameSlot`, restricted). -/
theorem highSourceLocks_sameSlot (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} {σ H : Nat} (hR : RegularRelayed r g z)
    (hO : OptimisticRelayed r g z) (hF : CommitteeHonestHalf r σ) (hE : HonestEmitsOnce r)
    (hg : g ≤ 4 * r.1.ΔAC * σ) :
    ∀ l₁ n₁ l₂ n₂, HighSourceLock r σ H l₁ n₁ → HighSourceLock r σ H l₂ n₂ →
      l₁.slot = l₂.slot → 4 * r.1.ΔAC * l₁.slot + 3 * r.1.ΔAC ≤ z →
      NodesComparable r l₁.target l₂.target :=
  fun l₁ n₁ l₂ n₂ h₁ h₂ => sourceLocks_sameSlot hv hnc hR hO hF hE hg l₁ n₁ l₂ n₂
    (highSourceLock_iff.mp h₁).1 (highSourceLock_iff.mp h₂).1

end Consensus.EpbsGoldilocks

end
