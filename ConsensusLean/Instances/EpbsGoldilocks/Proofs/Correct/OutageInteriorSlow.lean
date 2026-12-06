module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderHistoricalSlow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.CoverLabel

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC ProtocolBlocks

/-- Compare a fresh interior slow target using a pre-stop-served row of its
creation window. The current row comes from the actual writing tally; older
rows are the certificates required by `AC.slow_regular_saved`, in that same
call's frame. The floor input is from before the writer, not its output. -/
theorem outage_interior_slow_writer_compatible
    {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} (clean : CleanRun r) (adm : Admissible ep r avail)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (pre : ACServiceBefore r b₀) (kernel : PrefixKernel r b₀) {σ : Nat} {a P : Node}
    (origin : OriginBy r b₀ σ P) (below : RunExtends r a P)
    (sourceStart : 4 * r.1.ΔAC * σ ≤ T)
    {y : V} {i : Nat} {l : Lock} {q : Tally (Fintype.card V)} {x : Node}
    (written : WrittenBy r l (i + 1) y i q x) (regular : q.kind = .regular)
    (afterStop : b₀ < evtTime r i)
    (beforeRestore : 4 * r.1.ΔAC * q.slot + r.1.ΔAC < b₁)
    (floor : CompatibleNodes r a ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩)
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (entry : (eventLog r y i)[0]? = some e) (call : e.cut = .ac ℓ)
    (tally : q ∈ tallyDelta e) (frame : q.frame = eraseFrame ℓ.frame)
    (saved : ∀ m : Nat, (q.slot : Int) - ep.k < m → m < q.slot →
      ∃ u, e.acPre.saved m = some u ∧ Extends q.frame l.target u) :
    CompatibleNodes r a l.target := by
  sorry

end Consensus.EpbsGoldilocks.Correct

end
