module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast

/-! # The three parts of `StatusCast`

`StatusCast` (StatusCast.lean) holds three facts at the tally `q` recording a later honest cast
`c` above a FULL or EMPTY source `L`: the walk's recorded anchor and domain (`StatusWalkInput`),
a cover for the source's status among the recorded beacon votes (`StatusCoverInput`), and the
sampling of the FULL edges at or below the source before `c`'s deadline (`StatusReadyInput`).
`statusCast_of_parts` assembles them. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **(a) The recorded walk**: `L`'s beacon is in the cast frame, the recorded anchor is not above
`⟨B, PENDING⟩` or is above `L.target`, and `L.target` is in the recorded domain. -/
def StatusWalkInput (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
    L.slot < c.slot →
    BallotAbove r L.target.root c →
    (∀ b j', j' < j → EmittedAt r b j' → r.2.cutTime (j' + 1) ≤ z →
      L.slot < b.slot → BallotAbove r L.target.root b →
      RunExtends r L.target b.target) →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      ∃ B ∈ q.frame.tree, B.root = L.target.root ∧
        ∀ a d, q.walkDomain = some (a, d) →
          (¬ Extends q.frame ⟨B.root, .pending⟩ a ∨ a = ⟨B.root, .pending⟩ ∨
            Extends q.frame L.target a) ∧ d L.target

/-- **(b) The cover**: the recorded beacon votes carry a cover for `L.target`
(`chooseStatus_of_carried_cover`). -/
def StatusCoverInput (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
    L.slot < c.slot →
    BallotAbove r L.target.root c →
    (∀ b j', j' < j → EmittedAt r b j' → r.2.cutTime (j' + 1) ≤ z →
      L.slot < b.slot → BallotAbove r L.target.root b →
      RunExtends r L.target b.target) →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      ∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
        (∀ i ∈ S, ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
          Extends q.frame L.target v.target) ∧
        K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
          2 * S.card

/-- **(c) Readiness**: every FULL edge at or below `L.target` in the cast frame was sampled
before `c`'s deadline, in the voter's state before the event. -/
def StatusReadyInput (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
    L.slot < c.slot →
    BallotAbove r L.target.root c →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ L.target →
        ReadyPayload C
          (fun p => ∃ u, (p, u) ∈ (Reads.atCut r (r.2.key c.signer) j).node.ac.envelopes)
          (fun p => ∃ u < (Family.params (Reads.atCut r (r.2.key c.signer) j)).ts c.slot +
            (Family.params (Reads.atCut r (r.2.key c.signer) j)).Δ,
            (⟨p.slot, p.root, p.payload⟩, u) ∈
              (Reads.atCut r (r.2.key c.signer) j).node.ac.observations) id

theorem statusWalkInput_iff {Q : Lock → Nat → Prop} {z : Time} : StatusWalkInput r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
      L.slot < c.slot →
      BallotAbove r L.target.root c →
      (∀ b j', j' < j → EmittedAt r b j' → r.2.cutTime (j' + 1) ≤ z →
        L.slot < b.slot → BallotAbove r L.target.root b →
        RunExtends r L.target b.target) →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        ∃ B ∈ q.frame.tree, B.root = L.target.root ∧
          ∀ a d, q.walkDomain = some (a, d) →
            (¬ Extends q.frame ⟨B.root, .pending⟩ a ∨ a = ⟨B.root, .pending⟩ ∨
              Extends q.frame L.target a) ∧ d L.target := Iff.rfl

theorem statusCoverInput_iff {Q : Lock → Nat → Prop} {z : Time} : StatusCoverInput r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
      L.slot < c.slot →
      BallotAbove r L.target.root c →
      (∀ b j', j' < j → EmittedAt r b j' → r.2.cutTime (j' + 1) ≤ z →
        L.slot < b.slot → BallotAbove r L.target.root b →
        RunExtends r L.target b.target) →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        ∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
          (∀ i ∈ S, ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
            Extends q.frame L.target v.target) ∧
          K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
            2 * S.card := Iff.rfl

theorem statusReadyInput_iff {Q : Lock → Nat → Prop} {z : Time} : StatusReadyInput r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j → r.2.cutTime (j + 1) ≤ z →
      L.slot < c.slot →
      BallotAbove r L.target.root c →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ L.target →
          ReadyPayload C
            (fun p => ∃ u, (p, u) ∈ (Reads.atCut r (r.2.key c.signer) j).node.ac.envelopes)
            (fun p => ∃ u < (Family.params (Reads.atCut r (r.2.key c.signer) j)).ts c.slot +
              (Family.params (Reads.atCut r (r.2.key c.signer) j)).Δ,
              (⟨p.slot, p.root, p.payload⟩, u) ∈
                (Reads.atCut r (r.2.key c.signer) j).node.ac.observations) id := Iff.rfl

/-- **`StatusCast` from its three parts.** -/
theorem statusCast_of_parts {Q : Lock → Nat → Prop} {z : Time} (hW : StatusWalkInput r Q z)
    (hC : StatusCoverInput r Q z) (hR : StatusReadyInput r Q z) : StatusCast r Q z := by
  rw [statusCast_iff]
  intro L n hL hst c j hc hjz hlt hab hprior q hq hqe
  obtain ⟨B, hB, hBr, hw⟩ := hW L n hL hst c j hc hjz hlt hab hprior q hq hqe
  exact ⟨B, hB, hBr, hw, hC L n hL hst c j hc hjz hlt hab hprior q hq hqe,
    hR L n hL hst c j hc hjz hlt hab q hq hqe⟩

end Consensus.EpbsGoldilocks

end
