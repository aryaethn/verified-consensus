module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- A raw regular result, including one vetoed by the writer, is comparable with the
protected read when opponents account for at most half of the actual participants and every
resolved ballot outside the opponents extends the read. The result's own strict majority
supplies the common supporting ballot. -/
theorem outage_regular_result_compatible_of_holders {r : (epbsSystem ep V).Run}
    (clean : CleanRun r) {v : V} {j : Nat} {q : Tally (Fintype.card V)} {a x : Node}
    (hj : j < r.2.events.length) (hh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    (hq : q ∈ Reads.talliesAt r v j) (hk : q.kind = .regular)
    (hc : Compat.Confirms (Family.params (Reads.atCut r v j)) q x)
    {O : Finset (Fin (Fintype.card V))} (hcount : 2 * O.card ≤ q.heads.participants.card)
    (hcarry : ∀ b ∈ q.heads.held, b ∈ q.heads.support → b.signer ∉ O →
      RunExtends r a b.target) : CompatibleNodes r a x := by
  have hr := ((Compat.confirms_iff.mp hc).resolve_right (fun h => by rw [hk] at h; cases h.1)).2
  have hmaj : q.heads.participants.card < 2 * q.heads.score (Extends q.frame x) :=
    (Confirmation.deepest_spec hr).1.2
  obtain ⟨S, hS, _, hballot⟩ := Compat.exists_score_set (D := q.heads) (P := Extends q.frame x)
  have hex : ∃ k ∈ S, k ∉ O := by
    by_contra! h
    have hle : S.card ≤ O.card := Finset.card_le_card h
    omega
  obtain ⟨k, hkS, hkO⟩ := hex
  obtain ⟨b, hb, hbk, hbs, hxb, _⟩ := hballot k hkS
  exact run_extends_total clean (hcarry b hb hbs (hbk ▸ hkO))
    (runExtends_of_tally clean.1 hj hh hq hxb)

end Consensus.EpbsGoldilocks.Correct

end
