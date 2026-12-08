module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Prefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Lemmas.Model.Laws

/-! # The outage reader's finalized floors

`outage_reader_floors` proves `OutageReaderFloors` with its body stated out: at every cut up
to the read cut, the reader's finalized PENDING node is comparable with the source read. At the
read cut the finalized block is genesis, below the genesis-rooted source, or the entry of an
honest attestation, comparable with the source by the live-fast compatibility
(`outage_cache_pending_compatible`). Earlier finalized blocks lie below the read cut's
(`finalized_pending_runExtends`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

private theorem honest_endCut'' {r : (epbsSystem ep V).Run} {v : V} {t : Time}
    (h : ReadyRead ep r v t) : HonestCut r v (((epbsSystem ep V).trace r).endCut t) := by
  change Nat.findGreatest (fun i => r.2.cutTime i ≤ t) r.2.events.length ≤ r.2.events.length ∧ _
  refine ⟨Nat.findGreatest_le _, fun hf => h.2.2.1 (r.2.faultyAt_mono ?_ hf)⟩
  exact Nat.findGreatest_spec (P := fun i => r.2.cutTime i ≤ t) (Nat.zero_le _)
    (by simpa only [Model.Run.cutTime] using h.1)

/-- **The outage reader's finalized floors.** The proposition `OutageReaderFloors`, stated
out: at every cut up to the read cut `k`, the reader's finalized PENDING node is comparable with
the source read `a`, given the live-fast compatibility of `a` through `k`. -/
theorem outage_reader_floors (r : (epbsSystem ep V).Run) {avail : PayloadId → Time → Prop}
    {T b₀ b₁ : Time} {x y : V} {t : Time}
    (clean : CleanRun r) (_adm : Relayed r avail) (hout : OutagePolicy r T b₀ b₁)
    (_pre : ACServiceBefore r b₀) (_post : PostStopService r b₁) (hx : ReadyRead ep r x T)
    (_ht : b₁ + 9 * r.1.ΔAC ≤ t) (hy : ReadyRead ep r y t) :
    let k := ((epbsSystem ep V).trace r).endCut t
    let a := confirmedRead r x T
    OutageLiveFastCompatible r a k → ∀ i ≤ k,
      CompatibleNodes r a ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ := by
  intro k a locks i hik
  have hk := honest_endCut'' hy
  have genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a :=
    genesis_le_confirmed clean.1 (honest_endCut'' hx)
  have hik' := finalized_pending_runExtends clean.1 clean.2 hik hk
  have floor : CompatibleNodes r a ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ := by
    by_cases hg : (Reads.atCut r y k).node.fg.F.root = ep.genesisRoot
    · rw [hg]
      exact Or.inr genesis
    · exact outage_cache_pending_compatible clean hout hk.1 locks (Or.inr rfl) hg
  rcases floor with hak | hka
  · exact run_extends_total clean hak hik'
  · exact Or.inr (runExtends_trans hik' hka)

end Consensus.EpbsGoldilocks.Correct

end
