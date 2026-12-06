module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService

/-! # Lock-target provenance up to a restored cast

Every lock of an honest AC call before `ts (s + 1) + Δ` has a target below the target of an
honest HEAD emitted at a strictly earlier event. Regular fast and slow locks are written from a
confirmation or score backed by an honest supporter of the written slot; optimistic locks from a
three-quarter quorum, which also contains an honest supporter (the caster's own ballot of the
slot is not yet cast when its optimistic tally runs); `live` and `unlock` only move a target to
an ancestor. The first-late-event induction of `early_named_entry` uses it for walk anchors (a
clipped live lock target); toFG sources are covered by `released_row_supporter`. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **A lock of an honest call before `ts (s + 1) + Δ` is below an earlier honest HEAD target.** -/
theorem restored_lock_provenance {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (adm : Admissible ep r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    {s : Nat} (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) :
    ∀ (x : V) (k p : Nat) (e : LogEntry (Family.params (Reads.atCut r x k))),
      HonestCut r x (k + 1) → evtTime r k < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC →
      (eventLog r x k)[p]? = some e → ∀ l ∈ e.acPre.locks,
        ∃ (b : HeadVote (Fintype.card V)) (m : Nat), m < k ∧ EmittedAt r b m ∧
          RunExtends r l.target b.target := by
  sorry

end Consensus.EpbsGoldilocks.Correct

end
