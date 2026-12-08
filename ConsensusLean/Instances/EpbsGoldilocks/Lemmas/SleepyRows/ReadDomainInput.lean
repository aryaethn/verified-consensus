module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation

/-! # Named inputs: the earlier read stays in the reader's walk domain

`ReadHeadCover` replays the reader's raw head at a later ready cut `k` over the earlier
confirmed read `x = confirmedReadAtCut r y i`. Both routes need `x` in the walk's domain
`AC.domain`: at the read cut `k` (the majority route, `ReadDomainAt`), and at every AC call of the
reader from its selection of the record above `x` to `k` (the lock route, `ReadDomainAlong`,
in the form `AC.step_keeps_armed_lock` takes: the call's erased frame and erased pre-state).
Neither is required once the finalized floor covers `x`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **Named input: the earlier read is in the walk domain at the later ready cut.** -/
def ReadDomainAt (r : (epbsSystem ep V).Run) : Prop :=
  ∀ y i k, i ≤ k → ReadyCut r y i → ReadyCut r y k →
    let x := confirmedReadAtCut r y i
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    ¬ RunExtends r x ⟨Φ.F.root, .pending⟩ → AC.domain (Family.params L) L.node.ac Φ Φ.tree x

theorem readDomainAt_iff {r : (epbsSystem ep V).Run} : ReadDomainAt r ↔
    ∀ y i k, i ≤ k → ReadyCut r y i → ReadyCut r y k →
      let x := confirmedReadAtCut r y i
      let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      ¬ RunExtends r x ⟨Φ.F.root, .pending⟩ →
        AC.domain (Family.params L) L.node.ac Φ Φ.tree x := Iff.rfl

/-- **Named input: the earlier read stays in the walk domain at every AC call of the reader from
its selection of the record to the later ready cut.** The record `c` of the reader at cut `i`
was selected by its own logged call `(j₀, q)` (a `SlottedConfirmation`); at each later AC call
`(j, p)` before `k` (after `q` within event `j₀`) whose post-event floor does not cover `x`, the
call's erased frame holds `x` above its floor, and `x` is in the walk domain of the call's
erased pre-state. -/
def ReadDomainAlong (r : (epbsSystem ep V).Run) : Prop :=
  ∀ y i k, i ≤ k → ReadyCut r y i → ReadyCut r y k →
    ∀ j₀ q s, j₀ < i →
      SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
    let x := confirmedReadAtCut r y i
    ∀ j, j₀ ≤ j → j < k →
      ¬ RunExtends r x ⟨(Reads.atCut r y (j + 1)).node.fg.F.root, .pending⟩ →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
        (eventLog r y j)[p]? = some e → (j = j₀ → q < p) →
      ∀ ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j))), e.cut = .ac ℓ →
        let Φ := eraseFrame ℓ.frame
        Extends Φ ⟨Φ.F.root, .pending⟩ x ∧
          AC.domain (Family.params (Reads.atCut r y j)) (eraseState e.acPre) Φ Φ.tree x

theorem readDomainAlong_iff {r : (epbsSystem ep V).Run} : ReadDomainAlong r ↔
    ∀ y i k, i ≤ k → ReadyCut r y i → ReadyCut r y k →
      ∀ j₀ q s, j₀ < i →
        SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed →
      let x := confirmedReadAtCut r y i
      ∀ j, j₀ ≤ j → j < k →
        ¬ RunExtends r x ⟨(Reads.atCut r y (j + 1)).node.fg.F.root, .pending⟩ →
        ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
          (eventLog r y j)[p]? = some e → (j = j₀ → q < p) →
        ∀ ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j))), e.cut = .ac ℓ →
          let Φ := eraseFrame ℓ.frame
          Extends Φ ⟨Φ.F.root, .pending⟩ x ∧
            AC.domain (Family.params (Reads.atCut r y j)) (eraseState e.acPre) Φ Φ.tree x :=
  Iff.rfl

end Consensus.EpbsGoldilocks

end
