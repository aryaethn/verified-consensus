module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain

/-! # An honest proposal is above an older fast lock's beacon

`OlderFastBeaconCarry` (D1's FastLocks.lean; stock `RegularTransfer.lean:244`,
`regular_later_heads_at`, second clause) from the proposer walk's covers: the cover
`ProposerStatusCover` of a node of any status gives `RunExtends r x ⟨b, PENDING⟩`
(`runExtends_of_proposerStatusCover`), and a refined path from a node to `b`'s PENDING node starts
at an honest block of the node's root that is an honest ancestor of `b`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A refined path from `x` to a beacon `C`'s node starts at a block of `x`'s root below `C`. -/
theorem anc_of_extends_to {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {C : Beacon n} (hC : C ∈ Φ.tree)
    {x : Node} {i : Status} (h : Extends Φ x ⟨C.root, i⟩) :
    ∃ L ∈ Φ.tree, L.root = x.root ∧ Φ.Anc L C := by
  rcases Relation.ReflTransGen.cases_head h with hx | ⟨y, hxy, hy⟩
  · exact ⟨C, hC, by rw [hx], .refl⟩
  · obtain ⟨A, hA, hAr, -⟩ := hxy
    have hx : x = ⟨A.root, x.status⟩ := by cases x; simp only at hAr ⊢; rw [hAr]
    rw [hx] at h
    obtain ⟨D, hD, hDr, hAD⟩ := anc_of_extends hRoot hA h
    obtain rfl : D = C := hRoot hD hC hDr
    exact ⟨A, hA, hAr, hAD⟩

/-- **`OlderFastBeaconCarry` from the proposer walk's covers.** For an honest proposal `b` made at
event `i`, if the proposer's walk covers the target of every older fast lock
`OlderFastBeaconCarry` ranges over (`ProposerStatusCover`, any status), then an honest block at
each target's root is an honest ancestor of `b`. -/
theorem olderFastBeaconCarry_of_proposer (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {b : Beacon (Fintype.card V)}
    (hb : Proposed ep r i b) (hpos : 0 < b.slot) (hbH : b ∈ HonestBlocks r)
    (hcut : HonestCut r (r.2.key b.proposer) i)
    (hcover : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
        ProposerStatusCover r i b l.target) :
    OlderFastBeaconCarry r b := by
  rw [olderFastBeaconCarry_iff]
  intro v n hn hvn hts l hl hf hk h2
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨B', -, hE⟩ := runExtends_of_proposerStatusCover hv hnc hb hpos hbH hcut
    (hcover v n hn hvn hts l hl hf hk h2)
  exact anc_of_extends_to (Φ := ⟨HonestBlocks r, B', ∅⟩) hinj hbH hE

/-- **The beacon carry of the high older fast locks from the proposer walk's covers**
(`olderFastBeaconCarry_of_proposer` restricted to targets high at `H`, as D1's
`fastLocksComparable_of_high` splits: the reset seed handles the other locks). -/
theorem olderFastBeaconCarry_high_of_proposer (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i H : Nat} {b : Beacon (Fintype.card V)}
    (hb : Proposed ep r i b) (hpos : 0 < b.slot) (hbH : b ∈ HonestBlocks r)
    (hcut : HonestCut r (r.2.key b.proposer) i)
    (hcover : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
        HighAt r H l.target.root → ProposerStatusCover r i b l.target) :
    ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r b.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
        HighAt r H l.target.root →
        ∃ L ∈ HonestBlocks r, L.root = l.target.root ∧ Goldilocks.Anc (HonestBlocks r) L b := by
  intro v n hn hvn hts l hl hf hk h2 hH
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨B', -, hE⟩ := runExtends_of_proposerStatusCover hv hnc hb hpos hbH hcut
    (hcover v n hn hvn hts l hl hf hk h2 hH)
  exact anc_of_extends_to (Φ := ⟨HonestBlocks r, B', ∅⟩) hinj hbH hE

end Consensus.EpbsGoldilocks

end
