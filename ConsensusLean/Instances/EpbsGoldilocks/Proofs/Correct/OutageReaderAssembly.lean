module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderAnchor

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- Read protection for the slotted source branch, using the reader's selected awake gate.
The source split and the joint producer run before this assembly. `nonGenesis` is the
temporary exclusion used by the local first-restored-cast proof. -/
theorem outage_read_point_of_selected_gate {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} {T b₀ b₁ t : Time} {x y : V} {σ : Nat} {P : Node}
    (clean : CleanRun r) (adm : Admissible ep r avail) (hout : OutagePolicy r T b₀ b₁)
    (pre : ACServiceBefore r b₀) (post : PostStopService r b₁) (kernel : PrefixKernel r b₀)
    (hx : ReadyRead ep r x T) (ht : b₁ + 9 * r.1.ΔAC ≤ t) (hy : ReadyRead ep r y t)
    (origin : OriginBy r b₀ σ P) (sourceStart : 4 * r.1.ΔAC * σ ≤ T)
    (below : RunExtends r (confirmedRead r x T) P)
    (nonGenesis : confirmedRead r x T ≠ ⟨ep.genesisRoot, .pending⟩ →
      ∀ σ P, OriginBy r b₀ σ P → 4 * r.1.ΔAC * σ ≤ T →
        RunExtends r (confirmedRead r x T) P → P.root ≠ ep.genesisRoot)
    (joint :
      let hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
      let sp := clock ep (Model.pubOf r.1) hn
      let j₁ := outageRestoredLabel sp b₁
      let a := confirmedRead r x T
      (∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
        (j₁ < v.slot ∨ v.slot = j₁ ∧ r.2.point.AwakeOnClosed (r.2.key v.signer)
          (outageWinStart sp b₀ r.2.horizon) (evtTime r i)) → RunExtends r a v.target) ∧
      (∀ n ≤ r.2.events.length,
        OutageHolderLine (r := r) hn T b₀ b₁ a n ∧ OutageLiveFastCompatible r a n ∧
        (∀ y, HonestCut r y n →
          let L := Reads.atCut r y n
          let Φ := Goldilocks.Node.frame L.node
          ∀ l ∈ L.node.ac.locks, (Family.params L).slot L.time ≤ l.expiry →
            (∃ B ∈ Φ.tree, B.root = l.target.root) → CompatibleNodes r a l.target))) :
    RunExtends r (confirmedRead r x T) (confirmedRead r y t) := by
  sorry

end Consensus.EpbsGoldilocks.Correct

end
