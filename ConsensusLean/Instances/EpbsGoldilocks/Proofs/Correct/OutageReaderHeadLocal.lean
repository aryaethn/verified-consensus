module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderHeadDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger

/-! # The outage reader head from the joint post-window lines

The run-local raw head at one post-recovery read (`outageReaderHead_at_read`) with its inputs
supplied by the joint post-window induction: the successor carry is its restored cast line at
slots after the first restored one, and the anchor and domain triple at the read is
`outage_reader_head_domain_of_read_cut` from the holder and live-fast lines and the stored locks
at the reader's honest end cut. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **The outage raw head extends the source read, from the joint post-window lines.** At a
post-recovery read cut, given the restored cast line and, at every cut, the holder line, the
live-fast compatibility and the stored-lock compatibility at honest cuts (the conclusion of the
joint post-window induction), the raw head extends `a` above the floor. -/
theorem outageReaderHead_of_lines {r : (epbsSystem ep V).Run} {avail : PayloadId → Time → Prop}
    {T b₀ b₁ : Time} {x y : V} {t : Time}
    (clean : CleanRun r) (adm : Relayed r avail) (hout : OutagePolicy r T b₀ b₁)
    (pre : ACServiceBefore r b₀) (post : PostStopService r b₁) (hx : ReadyRead ep r x T)
    (ht : b₁ + 9 * r.1.ΔAC ≤ t) (hy : ReadyRead ep r y t) :
    let hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
    let sp := clock ep (Model.pubOf r.1) hn
    let j₁ := outageRestoredLabel sp b₁
    let a := confirmedRead r x T
    let k := ((epbsSystem ep V).trace r).endCut t
    let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
    ((∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
      (j₁ < v.slot ∨ v.slot = j₁ ∧ r.2.point.AwakeOnClosed (r.2.key v.signer)
        (outageWinStart sp b₀ r.2.horizon) (evtTime r i)) → RunExtends r a v.target) ∧
    (∀ n ≤ r.2.events.length,
      OutageHolderLine (r := r) hn T b₀ b₁ a n ∧ OutageLiveFastCompatible r a n ∧
      (∀ y, HonestCut r y n →
        let L := Reads.atCut r y n
        let Φ := Goldilocks.Node.frame L.node
        ∀ l ∈ L.node.ac.locks, (Family.params L).slot L.time ≤ l.expiry →
          (∃ B ∈ Φ.tree, B.root = l.target.root) → CompatibleNodes r a l.target))) →
    Extends Φ ⟨Φ.F.root, .pending⟩ a → Extends Φ a (headReadAtCut r y k) := by
  intro hn sp j₁ a k Φ joint
  have hk : HonestCut r y k := honestCut_endCut clean.1 hy.1 hy.2.2.1
  exact outageReaderHead_at_read (x := x) clean adm hout pre post ht hy
    (fun v i hE h => joint.1 v i hE (Or.inl h))
    (outage_reader_head_domain_of_read_cut clean adm hout post hx ht hy
      (fun n hn => ⟨(joint.2 n hn).1, (joint.2 n hn).2.1⟩)
      (outageReaderStoredLocks_iff.mpr ((joint.2 k hk.1).2.2 y hk)))

end Consensus.EpbsGoldilocks.Correct

end
