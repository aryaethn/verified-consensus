module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The recorded cover beyond the first successor, using the status carry of earlier ballots. -/
def StatusCoverLater (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
    L.slot + 1 < c.slot →
    BallotAbove r L.target.root c →
    StatusPrior r Q z j →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
        (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
            Extends q.frame L.target v.target) ∧
        K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
          2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩

theorem statusCoverLater_iff {Q : Lock → Nat → Prop} {z : Time} : StatusCoverLater r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
      L.slot + 1 < c.slot →
      BallotAbove r L.target.root c →
      StatusPrior r Q z j →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
          (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
            ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
              Extends q.frame L.target v.target) ∧
          K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
            2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩ := Iff.rfl

/-- The first-successor count and the later view cover exhaust the later casts. -/
theorem statusCoverInput_of_first_later {Q : Lock → Nat → Prop} {z : Time}
    (hFirst : StatusFirstCover r Q z) (hLater : StatusCoverLater r Q z) :
    StatusCoverInput r Q z := by
  rw [statusCoverInput_iff]
  intro L n hL hst c j hc hjz hlt hab hprior q hq hqe hBf
  by_cases h1 : c.slot = L.slot + 1
  · exact statusFirstCover_iff.mp hFirst L n hL hst c j hc hjz h1 hab q hq hqe hBf
  · exact hLater L n hL hst c j hc hjz (by omega) hab hprior q hq hqe hBf

end Consensus.EpbsGoldilocks

end
