module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy

/-! # From run ancestry to the confirmed ledger

A proposal whose PENDING node is a run ancestor of a ready reader's confirmed tip is
on that reader's confirmed chain, with some status. Its input transactions are then in
the reader's confirmed ledger, whatever the status. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- **Pending ancestry gives the exact proposal on the confirmed chain.** -/
theorem onChain_of_runExtends (hclean : CleanRun r) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep r i B) {v : V} {u : Time} (hu : ReadyRead ep r v u)
    (h : RunExtends r ⟨B.root,.pending⟩ (confirmedRead r v u)) :
    ∃ status, OnChain ep r .confirmed v u B status := by
  sorry

/-- The input of a positive-slot beacon on the confirmed chain is in the confirmed ledger. -/
theorem mem_readAt_of_onChain {v : V} {u : Time} {B : Beacon (Fintype.card V)} {status : Status}
    (hpos : 0 < B.slot) (h : OnChain ep r .confirmed v u B status) {x : Tx}
    (hx : x ∈ Blocks.decodeTxs B.input) :
    x ∈ ((epbsSystem ep V).trace r).readAt .confirmed v u := by
  classical
  change x ∈ (Family.out (localAt ep r v u) .confirmed)
  unfold Family.out
  rw [List.mem_eraseDups, List.mem_flatMap]
  refine ⟨(B, status), h, ?_⟩
  simp only [Nat.pos_iff_ne_zero.mp hpos, ↓reduceIte]
  exact List.mem_append_left _ hx

end Consensus.EpbsGoldilocks

end
