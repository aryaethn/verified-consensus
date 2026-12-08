module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf

/-! # The voter covers in a drained run, with the committee bound discharged

`laterSlot_voterCover`, `statusFirstCountFast_of_writers` and `firstTransferLocks_of_writers`
take `CommitteeHonestHalf r σ` with `g ≤ ts σ`; in a drained run Healthy gives it
(`committeeHonestHalf_of_healthy_gst`), so these forms drop it. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The later-slot voter cover in a drained run** (`laterSlot_voterCover` with the committee
bound from Healthy). -/
theorem laterSlot_voterCover_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {σ : Nat} (hgσ : g ≤ 4 * r.1.ΔAC * σ) {m : Nat}
    (hσl : σ ≤ m) {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hnext : m + 1 < a.slot)
    (hprior : ∀ b j', j' < j → EmittedAt r b j' → m < b.slot → BallotAbove r P.root b)
    (hRH : RelayedHeads r (a.slot - 1) (r.2.key a.signer) j)
    (hRR : RelayedResolved r (a.slot - 1) (r.2.key a.signer) j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    let Φ := q.frame
    let t := q.time
    ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
      (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
        (1 < ((AC.views sp A Φ t false).held.filter
            fun (v : HeadVote sp.n) => v.signer = k).card ∨
          ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
            c ∈ (AC.views sp A Φ t false).support ∧
            Extends Φ ⟨b.root, .pending⟩ c.target)) ∧
      ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
        1 < ((AC.views sp A Φ t false).held.filter
          fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card :=
  have : Nonempty V := ⟨r.2.key a.signer⟩
  laterSlot_voterCover hv hnc hD (committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ) hgσ hσl hP
    ha hjz hnext hprior hRH hRR hq hqa hqh hA hb hbr

/-- **`StatusFirstCountFast` from the writers in a drained run** (`statusFirstCountFast_of_writers`
with the committee bound from Healthy). -/
theorem statusFirstCountFast_of_writers_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {σ : Nat} (hgσ : g ≤ 4 * r.1.ΔAC * σ)
    {Q : Lock → Nat → Prop} (hσ : ∀ L n, Q L n → σ ≤ L.slot)
    (hQn : ∀ L n, Q L n → n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)
    (hW : ∀ L n, Q L n → L.fast = true →
      ∃ v j q x, WrittenBy r L n v j q x ∧ FastWriter r L v j q) :
    StatusFirstCountFast r Q z := by
  refine statusFirstCountFast_iff.mpr (statusFirstCount_iff.mpr ?_)
  intro L n hL hst c j hc hjz h1 hab q hq hqe hBf
  have : Nonempty V := ⟨r.2.key c.signer⟩
  exact statusFirstCount_iff.mp (statusFirstCountFast_iff.mp
    (statusFirstCountFast_of_writers hv hnc hD (committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ)
      hgσ hσ hQn hW)) L n hL hst c j hc hjz h1 hab q hq hqe hBf

/-- **`FirstTransferLocks` from the writers in a drained run** (`firstTransferLocks_of_writers`
with the committee bound from Healthy). -/
theorem firstTransferLocks_of_writers_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {σ : Nat} (hgσ : g ≤ 4 * r.1.ΔAC * σ)
    {Q : Lock → Nat → Prop} (hσ : ∀ l n, Q l n → σ ≤ l.slot)
    (hQn : ∀ l n, Q l n → n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)
    (hW : ∀ l n, Q l n → l.fast = true ∧
      ∃ v j q x, WrittenBy r l n v j q x ∧ FastWriter r l v j q) :
    FirstTransferLocks r z Q := by
  refine firstTransferLocks_iff.mpr ?_
  intro l n hl P hP hPr a j ha hjz hls hlines hprior hRH hRR q hq hqa hqh A hOwn hvot hlocks
  have : Nonempty V := ⟨r.2.key a.signer⟩
  exact firstTransferLocks_iff.mp (firstTransferLocks_of_writers hv hnc hD
    (committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ) hgσ hσ hQn hW) l n hl P hP hPr a j ha
    hjz hls hlines hprior hRH hRR q hq hqa hqh A hOwn hvot hlocks

end Consensus.EpbsGoldilocks

end
