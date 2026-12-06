module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadViable
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares

/-! # The walk-head viability of the window's casts

The `walkHeadViable` input of the seedless window (`WarmWindowInputs`): at an honest cast of the
window, for any walk input state that emits the ballot and presents its walk head, the walk
head's beacon is a viable head of the cast frame or has a viable current-slot child. It is
`walk_beacon_viable_or_gate_of_receipts` at every window cast, given that lemma's lock-line
premise at the cast (`hLines`: an actual walk input state whose unexpired locks above the
recorded anchor have their line in the recorded domain, or are an older EMPTY lock under a
half-committee FULL support with the PENDING line in the domain). The fault margin comes from
health. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Walk-head viability at the window's casts, from the casts' lock lines** (the
`walkHeadViable` field of `WarmWindowInputs`, with the lock-line premise of
`walk_beacon_viable_or_gate_of_receipts` at each window cast as the named input `hLines`). -/
theorem walkHeadViable_of_lines {g : Time} {s₀ N : Nat} (hc : CleanRun r)
    (hLines : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (a : HeadVote (Fintype.card V)),
      slotStart r s₀ ≤ evtTime r j → evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC →
      q ∈ Reads.talliesAt r y j → q.emittedHead = some a → r.2.point.HonestAt y q.time →
      g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) → 0 < a.slot →
      let sp := Family.params (Reads.atCut r y j)
      ∃ U, WalkInput sp q false U ∧ ∀ aq dq, q.walkDomain = some (aq, dq) →
        ∀ L ∈ U.locks, sp.slot q.time ≤ L.expiry → Extends q.frame aq L.target →
          (∀ x, Extends q.frame x L.target → dq x) ∨
            ∃ B ∈ q.frame.tree, L.target = ⟨B.root, .empty⟩ ∧ L.slot < sp.slot q.time - 1 ∧
              (∃ H : Finset (Fin sp.n), sp.committeeSize ≤ 2 * H.card ∧
                ∀ k ∈ H, ∃ v ∈ q.heads.support, v ∈ q.heads.held ∧ v.signer = k ∧
                  Extends q.frame ⟨B.root, .full⟩ v.target) ∧
              (∀ x, Extends q.frame x ⟨B.root, .pending⟩ → dq x)) :
    (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r →
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (a : HeadVote (Fintype.card V)),
      slotStart r s₀ ≤ evtTime r j → evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC →
      q ∈ Reads.talliesAt r y j → q.emittedHead = some a → r.2.point.HonestAt y q.time →
      g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) → 0 < a.slot →
      let sp := Family.params (Reads.atCut r y j)
      ∀ A, WalkInput sp q false A →
        (∃ self em, em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head a) →
        let H := (AC.walk sp A q.frame q.time false).2.1
        (∃ k, a.target = AC.present H ((AC.beacon sp q.frame H).slot == sp.slot q.time || k)) →
        AC.beacon sp q.frame H ∈ q.frame.viableHeads ∨
          ∃ C ∈ q.frame.viableHeads, C.parent = some (AC.beacon sp q.frame H).root ∧
            C.slot = sp.slot q.time := by
  intro hH y j q a hlo hhi hq hqa hy hg hs sp A hA _ H _
  exact walk_beacon_viable_or_gate_of_receipts hc
    (horizon_faults_below_intersection hH.2.1.1) hq hqa hs
    (hLines y j q a hlo hhi hq hqa hy hg hs) A hA

end Consensus.EpbsGoldilocks

end
