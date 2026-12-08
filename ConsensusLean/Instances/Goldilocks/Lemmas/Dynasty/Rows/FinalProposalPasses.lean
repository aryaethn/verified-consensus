module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SourceCoverDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProposalLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ChainAccountability
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftHonestRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.BoundedHighVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SelectedEventLaws
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSync
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeHealthyPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalUpdate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedHighRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OriginSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.LockWriter
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Healing.Proposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ProposalCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Earlier high origins below a bounded post-drain proposal head -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- **A high self-naming left entry compares with a target compatible with the earlier
writes**: with every high origin written before the reader's cut and, under the cover, every
healed member below a result or optimistic write of label at most the reader's slot made before
the cut. Inside the deep quarantine the entry is below the signer's high origin (R1); after it,
below a healed member of the cover (S1). -/
theorem final_entry_compatible_before (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {y : Fin (Fintype.card V)} {k : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ Q.deadline)
    (hle : ∀ q < k, Q.trace.time q ≤ t) (hy : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    {E W : Blk Q.params} (hE : E ∈ (Q.trace.state y k).fg.tree)
    (hW : W ∈ (Q.trace.state y k).fg.tree) (hEW : (Q.trace.state y k).fg.Anc E W)
    (hET : ((Q.trace.state y k).fg.σ E.root).Th = E.root)
    (hEh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state y k).fg.σ E.root).h)
    (hlt : ((Q.trace.state y k).fg.σ E.root).h < ((Q.trace.state y k).fg.σ W.root).h)
    {O : Blk Q.params}
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      r < k → Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O' O)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline →
      ∀ C l (x : Fin (Fintype.card V)) w O' OV, w < k →
      Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time w) →
      Compose.Growing.HealedOrigin Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C l (Q.trace.time w) →
      (AC.ResultAt Q.trace.projAC x w l O' OV ∨ AC.OptimisticLockAt Q.trace.projAC x w l O' OV) →
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C O' →
      l ≤ Q.params.slot t →
      Compatible (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C O) :
    Compatible (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) E O := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  classical
  obtain ⟨hpos, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  have hbh := Q.deadline_bounded
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := Simulation.projectedTrace_honest_blocks_coherent S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have srcAll := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  have pairing := Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn Q.trace
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
  obtain ⟨X, hX, att, ha, hav, hah, haT⟩ := native_left_honest_row S (cfg.policies M) Q.run
    Q.hn Q.valid Q.observationBudget.1 y k t ht
    (fun q hq => by simpa only [projectedTrace_time] using hle q hq) hy hW hEW hlt
  have havt : Q.run.2.key att.val ∉ Q.run.2.faultyAt t :=
    fun hf => hav (Q.run.2.faultyAt_mono (htb.trans hbh) hf)
  by_cases hqt : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst t
  · have havz : att.val ∈ (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        (max (Healing.cutZ Q.params.toParams Q.gst) t) :=
      fun hf => hav (Q.run.2.faultyAt_mono (max_le (hzd.trans hbh) (htb.trans hbh)) hf)
    obtain ⟨_, _, _, _, d, hdk, _, _, _, r', hr'd, l', O', ho', hEO'⟩ :=
      Generic.selected_left_entry_origin_of_rows_geometry Gall srcAll pairing hrun hU
        hac.localRun hac.vstart ht (htb.trans hbh) hle hy hz0 (hzd.trans hbh) hsnap hqt
        hE hET hEh ⟨X, hX, att, ha, havz, hah, haT⟩
    exact Compose.Growing.compatible_of_anc_left hU hEO' (hO1 _ _ _ _ ho' (hr'd.trans hdk))
  · have hq' := hqt
    simp only [Healing.Growing.ResetPremisesUpTo.InQuarantine, not_forall] at hq'
    obtain ⟨D, hD, hDt⟩ := hq'
    have hc : Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline := by
      rcases hcover with hq | hc
      · exact absurd ((htb.trans (hq D hD))) hDt
      · exact hc
    have hzt : Healing.cutZ Q.params.toParams Q.gst ≤ t := by
      have := Q.params.toParams.hΔ
      have hD0 : (0 : Time) ≤ D := Nat.cast_nonneg _
      have : (0 : Time) ≤ 4 * D * Q.params.Δ := by positivity
      linarith [not_le.mp hDt]
    obtain ⟨m, hmk, -, k', hk'm, -, D', ⟨q, hqk', hD', hD'T⟩, w, hwk', C, l', O', OV, hC,
        ⟨zw, -, hzw, hwit⟩, hD'C, hCO'⟩ :=
      native_high_row_member S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
        Q.observationBudget.1 Q.gst _ _ _ _ _ _ hrun pairing _ hac.localRun hac.vstart a
        (Healing.cutZ Q.params.toParams Q.gst + 4 * D * Q.params.Δ) t c ht (htb.trans hbh)
        hzt hz0 hsnap
        (fun k _ D' hD' => by
          obtain rfl : D' = D := Option.some.inj (hD'.symm.trans hD)
          assumption)
        (by have := hc.drain_le D hD; linarith [Q.params.toParams.hΔ])
        y k hle hy X hX att ha havt (hah ▸ hEh)
    have hqt : ∀ j < q, Q.trace.time j ≤ t := fun j hj => hle j (by omega)
    have hED' : Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) E D' :=
      Compose.Growing.selected_source_link_of_geometry Gall hU ht hle hy ht (htb.trans hbh)
        hqt havt hE hD' (hD'T.trans (haT.trans hET))
    have hwt : Q.trace.time w ≤ t := hle w (by omega)
    -- the member's label is at most the slot of its write
    have hlw : (l' : Int) ≤ (Q.params.slot (Q.trace.time w) : Int) := by
      rcases hwit with ⟨ell', hu, -⟩ | ⟨ell', A', -, hsl, -⟩
      · have htw : Q.trace.time w = Q.params.ts l' + 6 * Q.params.Δ := hu.2.2.1
        exact (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg w) l').mp
          (by linarith [Q.params.toParams.hΔ])
      · exact_mod_cast (show Q.params.slot (Q.trace.time w) = l' from hsl).ge
    have hst : Q.params.slot (Q.trace.time w) ≤ Q.params.slot t :=
      AC.slot_mono Q.params (hrun.time_nonneg w) hwt
    exact Compose.Growing.compatible_of_anc_left hU (hED'.trans hD'C)
      (hO2 hc C l' zw w O' OV (by omega) hzw hC hwit hCO' (by omega))

set_option backward.isDefEq.respectTransparency false in
/-- A high self-naming left entry of a bounded honest reader is compatible with
every bounded high origin: `final_entry_compatible_before` with time-bounded writes. -/
private theorem final_entry_compatible (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {y : Fin (Fintype.card V)} {k : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ Q.deadline)
    (hle : ∀ q < k, Q.trace.time q ≤ t) (hy : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    {E W : Blk Q.params} (hE : E ∈ (Q.trace.state y k).fg.tree)
    (hW : W ∈ (Q.trace.state y k).fg.tree) (hEW : (Q.trace.state y k).fg.Anc E W)
    (hET : ((Q.trace.state y k).fg.σ E.root).Th = E.root)
    (hEh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state y k).fg.σ E.root).h)
    (hlt : ((Q.trace.state y k).fg.σ E.root).h < ((Q.trace.state y k).fg.σ W.root).h)
    {O : Blk Q.params}
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ t → Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O' O)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline →
      s ≤ Q.params.slot t →
      Compatible (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C O) :
    Compatible (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) E O :=
  final_entry_compatible_before Q hcover ht htb hle hy hE hW hEW hET hEh hlt
    (fun z r l O' ho hr => hO1 z r l O' ho (hle r hr))
    fun hc C l _ w _ _ hw _ hC _ _ hl => hO2 hc C l (hC.mono ((hle w hw).trans htb)) hl

set_option backward.isDefEq.respectTransparency false in
/-- **The finalized cache compares with a target compatible with the earlier writes**: with
every high origin written before the reader's cut and, under the cover, every healed member
below a result or optimistic write before the cut of label at most the cut's slot. A high cache
is below the justified entry; a low cache is below the target by `hlow`. -/
theorem final_finalized_compatible_before (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {z : Fin (Fintype.card V)} {c : Nat}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time c))
    (hcb : Q.trace.time c ≤ Q.deadline)
    {O : Blk Q.params}
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      r < c → Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O' O)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline →
      ∀ C l (x : Fin (Fintype.card V)) w O' OV, w < c →
      Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time w) →
      Compose.Growing.HealedOrigin Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C l (Q.trace.time w) →
      (AC.ResultAt Q.trace.projAC x w l O' OV ∨ AC.OptimisticLockAt Q.trace.projAC x w l O' OV) →
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C O' →
      l ≤ Q.params.slot (Q.trace.time c) →
      Compatible (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C O)
    (hlow : (Q.trace.state z c).fg.hj ≤ Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst →
      Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) (Q.trace.state z c).fg.F O) :
    Compatible (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) (Q.trace.state z c).fg.F O := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hbh := Q.deadline_bounded
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hU := Simulation.projectedTrace_honest_blocks_coherent S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have ht := hrun.time_nonneg c
  have hle : ∀ q < c, Q.trace.time q ≤ Q.trace.time c := fun _ hq => hrun.time_mono hq.le
  have hcb' := hcb.trans hbh
  have hsub : (Q.trace.state z c).fg.tree ⊆ Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    fun _ h => ⟨z, c, Q.trace.time c, ht, hle, hz, h⟩
  by_cases hh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        (Q.trace.state z c).fg.hj
  · obtain ⟨-, hJm, hFJ, ⟨C, hC, hCJ, hChj⟩, -⟩ := Gall.cache z c _ ht hcb' hle hz
    rcases Gall.J_self_entry z c _ ht hcb' hle hz with ⟨-, h0⟩ | ⟨hJh, hJT⟩
    · omega
    obtain ⟨X, hX, hXr, hXC, -⟩ := Gall.J_entry z c _ ht hcb' hle hz C hC
    obtain rfl : X = (Q.trace.state z c).fg.J := hU.1 (hsub hX) (hsub hJm) (hXr.trans hCJ)
    have hCh := (Gall.chain z c _ ht hcb' hle hz C hC).2.1
    exact Compose.Growing.compatible_of_anc_left hU (hFJ.mono hsub)
      (final_entry_compatible_before Q hcover ht hcb hle hz hJm hC hXC hJT (by omega)
        (by omega) hO1 hO2)
  · exact Or.inl (hlow (by omega))

set_option backward.isDefEq.respectTransparency false in
/-- The finalized cache of a bounded honest reader compares with a target that is
compatible with every bounded high origin and healed member: `final_finalized_compatible_before`
with time-bounded writes. -/
theorem final_finalized_compatible (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {z : Fin (Fintype.card V)} {c : Nat}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time c))
    (hcb : Q.trace.time c ≤ Q.deadline)
    {O : Blk Q.params}
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ Q.trace.time c → Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O' O)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline →
      s ≤ Q.params.slot (Q.trace.time c) →
      Compatible (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C O)
    (hlow : (Q.trace.state z c).fg.hj ≤ Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst →
      Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) (Q.trace.state z c).fg.F O) :
    Compatible (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) (Q.trace.state z c).fg.F O :=
  final_finalized_compatible_before Q hcover hz hcb
    (fun z r l O' ho hr => hO1 z r l O' ho (Simulation.projectedTrace_time_mono S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid hr.le))
    (fun hc C l _ _ _ _ hw _ hC _ _ hl => hO2 hc C l
      (hC.mono ((Simulation.projectedTrace_time_mono S (fun n => (cfg.policies M n).toFGPolicy)
        Q.run.2 Q.hn Q.valid hw.le).trans hcb)) hl) hlow

set_option backward.isDefEq.respectTransparency false in
/-- Time-scoped form (writes by `T`) of `final_held_viable_descendant_at`.
 **Store-level viability of a held high target.** At a state of a reader honest at
`t ≤` deadline, every earlier cut at a time `≤ t`, a held high target
compatible with every bounded high origin and healed member has a
viable descendant in the store. No call or frame is involved. -/
theorem final_held_viable_descendant_at_upTo (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {p : Fin (Fintype.card V)} {c : Nat} {t : Time} (ht : 0 ≤ t) (hcb : t ≤ Q.deadline)
    (hle : ∀ q < c, Q.trace.time q ≤ t) (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt t)
    {T : Time} (htT : t ≤ T)
    {B : Blk Q.params}
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ T → Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s T →
      Compatible (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : B ∈ (Q.trace.state p c).fg.tree → Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state p c).fg.σ B.root).h)
    (hBs : B ∈ (Q.trace.state p c).fg.tree) :
    ∃ W ∈ (Q.trace.state p c).fg.tree, (Q.trace.state p c).fg.Anc B W ∧
      (Q.trace.state p c).fg.IsViable W := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hbh := Q.deadline_bounded
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hU := Simulation.projectedTrace_honest_blocks_coherent S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have hcb' := hcb.trans hbh
  have hsub : (Q.trace.state p c).fg.tree ⊆ Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    fun _ h => ⟨p, c, t, ht, hle, hpH, h⟩
  have hanc : ∀ {X Y : Blk Q.params}, Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) X Y →
      Y ∈ (Q.trace.state p c).fg.tree → (Q.trace.state p c).fg.Anc X Y :=
    fun h hY => Gall.lift_anc p c _ ht hcb' hle hpH _ _ h hY
  have hBh := hhigh hBs
  obtain ⟨-, hJm, hFJ, ⟨Bj, hBj, hBjJ, hBjhj⟩, -, ⟨C, hC, hCh⟩, -⟩ :=
    Gall.cache p c _ ht hcb' hle hpH
  have hjm := Gall.hj_lt_hmax p c _ ht hcb' hle hpH
  have hcmp : ∀ {E W : Blk Q.params}, E ∈ (Q.trace.state p c).fg.tree →
      W ∈ (Q.trace.state p c).fg.tree →
      ((Q.trace.state p c).fg.σ E.root).Th = E.root →
      Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
          ((Q.trace.state p c).fg.σ E.root).h →
      (Q.trace.state p c).fg.Anc E W →
      ((Q.trace.state p c).fg.σ E.root).h < ((Q.trace.state p c).fg.σ W.root).h →
      Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) E B :=
    fun hE hW hET hEh hEW hlt =>
      final_entry_compatible_before Q hcover ht hcb hle hpH hE hW hEW hET hEh hlt
        (fun z r l O' ho hr => hO1 z r l O' ho ((hle r hr).trans htT))
        fun hc C l _ w _ _ hw _ hC _ _ _ => hO2 hc C l (hC.mono ((hle w hw).trans htT))
  by_cases hm : (Q.trace.state p c).fg.hmax ≤ ((Q.trace.state p c).fg.σ B.root).h
  · exact ⟨B, hBs, .refl, Or.inl hm⟩
  by_cases hlow : ((Q.trace.state p c).fg.σ B.root).h + 2 ≤ (Q.trace.state p c).fg.hmax
  · obtain ⟨E, hE, hEC, hEh, hET⟩ := Gall.entry_at_height p c _ ht hcb' hle hpH C hC
      ((Q.trace.state p c).fg.hmax - 1) (by omega) (by omega)
    have hBE : Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B E := by
      rcases hcmp hE hC hET (by omega) hEC (by omega) with h | h
      · have := (Gall.height p c _ ht hcb' hle hpH E B (hanc h hBs)).1
        omega
      · exact h
    exact ⟨C, hC, (hanc hBE hE).trans hEC, Or.inl hCh.ge⟩
  have hBm : ((Q.trace.state p c).fg.σ B.root).h + 1 = (Q.trace.state p c).fg.hmax := by
    omega
  by_cases hgap : (Q.trace.state p c).fg.hj + 1 < (Q.trace.state p c).fg.hmax
  · exact ⟨B, hBs, .refl, Or.inr ⟨hBm, Or.inl hgap⟩⟩
  obtain ⟨EJ, hEJ, hEJr, hEJB, hcase⟩ := Gall.J_entry p c _ ht hcb' hle hpH Bj hBj
  obtain rfl : EJ = (Q.trace.state p c).fg.J :=
    hU.1 (hsub hEJ) (hsub hJm) (hEJr.trans hBjJ)
  rcases hcase with ⟨hg, -⟩ | ⟨hJh, hJT⟩
  · refine ⟨B, hBs, .refl, Or.inr ⟨hBm, Or.inr ?_⟩⟩
    rw [hg]
    exact (Gall.genesis p c _ ht hcb' hle hpH).2.2.2.2 B hBs
  have hJlt : ((Q.trace.state p c).fg.σ (Q.trace.state p c).fg.J.root).h <
      ((Q.trace.state p c).fg.σ Bj.root).h := by
    have := (Gall.chain p c _ ht hcb' hle hpH Bj hBj).2.1
    omega
  rcases hcmp hJm hBj hJT (by omega) hEJB hJlt with h | h
  · exact ⟨B, hBs, .refl, Or.inr ⟨hBm, Or.inr (hanc h hBs)⟩⟩
  · exact ⟨(Q.trace.state p c).fg.J, hJm, hanc h hJm, Or.inr ⟨by omega, Or.inr .refl⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Store-level viability of a held high target.** At a state of a reader honest at
`t ≤` deadline, every earlier cut at a time `≤ t`, a held high target
compatible with every bounded high origin and healed member has a
viable descendant in the store. No call or frame is involved. -/
theorem final_held_viable_descendant_at (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {p : Fin (Fintype.card V)} {c : Nat} {t : Time} (ht : 0 ≤ t) (hcb : t ≤ Q.deadline)
    (hle : ∀ q < c, Q.trace.time q ≤ t) (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt t)
    {B : Blk Q.params}
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ Q.deadline → Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline →
      Compatible (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : B ∈ (Q.trace.state p c).fg.tree → Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state p c).fg.σ B.root).h)
    (hBs : B ∈ (Q.trace.state p c).fg.tree) :
    ∃ W ∈ (Q.trace.state p c).fg.tree, (Q.trace.state p c).fg.Anc B W ∧
      (Q.trace.state p c).fg.IsViable W :=
  final_held_viable_descendant_at_upTo (T := Q.deadline) Q hcover ht hcb hle hpH hcb hO1 hO2 hhigh
      hBs

set_option backward.isDefEq.respectTransparency false in
/-- `final_held_viable_descendant_at` at the time of the cut itself. -/
theorem final_held_viable_descendant (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {p : Fin (Fintype.card V)} {c : Nat}
    (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time c))
    (hcb : Q.trace.time c ≤ Q.deadline)
    {B : Blk Q.params}
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ Q.deadline → Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline →
      Compatible (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : B ∈ (Q.trace.state p c).fg.tree → Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state p c).fg.σ B.root).h)
    (hBs : B ∈ (Q.trace.state p c).fg.tree) :
    ∃ W ∈ (Q.trace.state p c).fg.tree, (Q.trace.state p c).fg.Anc B W ∧
      (Q.trace.state p c).fg.IsViable W :=
  final_held_viable_descendant_at Q hcover
    ((Simulation.projectedTrace_goldilocksRun S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2
      Q.hn Q.valid Q.noCollision).toLocalRun.time_nonneg c) hcb
    (fun _ hq => (Simulation.projectedTrace_goldilocksRun S (fun n => (cfg.policies M n).toFGPolicy)
      Q.run.2 Q.hn Q.valid Q.noCollision).toLocalRun.time_mono hq.le) hpH hO1 hO2 hhigh hBs

set_option backward.isDefEq.respectTransparency false in
/-- Time-scoped form (writes by `T`) of `final_held_viable_descendant`.
 `final_held_viable_descendant_at` at the time of the cut itself. -/
theorem final_held_viable_descendant_upTo (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {p : Fin (Fintype.card V)} {c : Nat}
    (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time c))
    (hcb : Q.trace.time c ≤ Q.deadline)
    {T : Time} (hcT : Q.trace.time c ≤ T)
    {B : Blk Q.params}
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ T → Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s T →
      Compatible (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : B ∈ (Q.trace.state p c).fg.tree → Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state p c).fg.σ B.root).h)
    (hBs : B ∈ (Q.trace.state p c).fg.tree) :
    ∃ W ∈ (Q.trace.state p c).fg.tree, (Q.trace.state p c).fg.Anc B W ∧
      (Q.trace.state p c).fg.IsViable W :=
  final_held_viable_descendant_at_upTo Q hcover
    ((Simulation.projectedTrace_goldilocksRun S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2
      Q.hn Q.valid Q.noCollision).toLocalRun.time_nonneg c) hcb
    (fun _ hq => (Simulation.projectedTrace_goldilocksRun S (fun n => (cfg.policies M n).toFGPolicy)
      Q.run.2 Q.hn Q.valid Q.noCollision).toLocalRun.time_mono hq.le) hpH hcT hO1 hO2 hhigh hBs

set_option backward.isDefEq.respectTransparency false in
/-- Time-scoped form (writes by `T`) of `final_held_origin_viable_at`.
 A held high target, compatible with every bounded high origin and healed member, is
viable at a state of a reader honest at `t ≤` deadline, every earlier cut at a time `≤ t`,
or below its finalized root. Held left entries above it are compared by the entry lemma;
no call is involved. -/
theorem final_held_origin_viable_at_upTo (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {p : Fin (Fintype.card V)} {c : Nat} {t : Time} (ht : 0 ≤ t) (hcb : t ≤ Q.deadline)
    (hle : ∀ q < c, Q.trace.time q ≤ t) (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt t)
    {T : Time} (htT : t ≤ T)
    {B : Blk Q.params}
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ T → Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s T →
      Compatible (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : B ∈ (Q.trace.state p c).fg.tree → Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state p c).fg.σ B.root).h)
    (hBt : B ∈ (Node.frame (Q.trace.state p c)).tree) :
    B ∈ (Node.frame (Q.trace.state p c)).viableTree (Node.frame (Q.trace.state p c)).tree ∨
      (Node.frame (Q.trace.state p c)).Anc B (Node.frame (Q.trace.state p c)).F := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hbh := Q.deadline_bounded
  have hU := Simulation.projectedTrace_honest_blocks_coherent S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have hcb' := hcb.trans hbh
  have hsub : (Q.trace.state p c).fg.tree ⊆ Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    fun _ h => ⟨p, c, t, ht, hle, hpH, h⟩
  have hPhi := Gall.frameOK p c t ht hcb' hle hpH
  have hPhiU : (Node.frame (Q.trace.state p c)).tree ⊆ Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) := fun _ h => hsub h.1
  have hBs : B ∈ (Q.trace.state p c).fg.tree := hBt.1
  have hFB : (Q.trace.state p c).fg.Anc (Q.trace.state p c).fg.F B := hBt.2
  obtain ⟨W, hW, hBW, hvW⟩ :=
    final_held_viable_descendant_at_upTo Q hcover ht hcb hle hpH htT hO1 hO2 hhigh hBs
  have hWf : W ∈ (Node.frame (Q.trace.state p c)).tree := ⟨hW, hFB.trans hBW⟩
  have hWv : W ∈ (Node.frame (Q.trace.state p c)).viableHeads := ⟨hW, hWf.2, hvW⟩
  exact Or.inl (Frame.mem_viableTree_iff.mpr ⟨hBt, hPhi.rooted.2 B hBt, W, hWf, hWv,
    ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi hPhiU hBt (hBW.mono hsub) hWf⟩)

set_option backward.isDefEq.respectTransparency false in
/-- A held high target, compatible with every bounded high origin and healed member, is
viable at a state of a reader honest at `t ≤` deadline, every earlier cut at a time `≤ t`,
or below its finalized root. Held left entries above it are compared by the entry lemma;
no call is involved. -/
theorem final_held_origin_viable_at (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {p : Fin (Fintype.card V)} {c : Nat} {t : Time} (ht : 0 ≤ t) (hcb : t ≤ Q.deadline)
    (hle : ∀ q < c, Q.trace.time q ≤ t) (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt t)
    {B : Blk Q.params}
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ Q.deadline → Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline →
      Compatible (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : B ∈ (Q.trace.state p c).fg.tree → Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state p c).fg.σ B.root).h)
    (hBt : B ∈ (Node.frame (Q.trace.state p c)).tree) :
    B ∈ (Node.frame (Q.trace.state p c)).viableTree (Node.frame (Q.trace.state p c)).tree ∨
      (Node.frame (Q.trace.state p c)).Anc B (Node.frame (Q.trace.state p c)).F :=
  final_held_origin_viable_at_upTo (T := Q.deadline) Q hcover ht hcb hle hpH hcb hO1 hO2 hhigh hBt

set_option backward.isDefEq.respectTransparency false in
/-- A held high target, compatible with every bounded high origin and healed member, is
viable at a bounded honest call, or below its finalized root. Held left entries above it
are compared by the entry lemma. -/
theorem final_held_origin_viable (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {p : Fin (Fintype.card V)} {c : Nat}
    (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time c))
    {ell : ACLabel (goldilocksNode Q.params)} (hc : Q.trace.projAC.CallAt p c ell)
    (hcb : Q.trace.time c ≤ Q.deadline)
    {B : Blk Q.params}
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ Q.deadline → Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline →
      Compatible (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : B ∈ (Q.trace.state p c).fg.tree → Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state p c).fg.σ B.root).h)
    (hBt : B ∈ ell.frame.tree) :
    B ∈ ell.frame.viableTree ell.frame.tree ∨ ell.frame.Anc B ell.frame.F := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have srcAll := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  have hfr := srcAll.frame p c ell hpH (hcb.trans Q.deadline_bounded)
    (Compose.projAC_callAt.mp hc)
  rw [hfr] at hBt ⊢
  exact final_held_origin_viable_at Q hcover (hrun.time_nonneg c) hcb
    (fun _ hq => hrun.time_mono hq.le) hpH hO1 hO2 hhigh hBt

set_option backward.isDefEq.respectTransparency false in
/-- Time-scoped form (writes by `T`) of `final_held_origin_viable`.
 A held high target, compatible with every bounded high origin and healed member, is
viable at a bounded honest call, or below its finalized root. Held left entries above it
are compared by the entry lemma. -/
theorem final_held_origin_viable_upTo (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {p : Fin (Fintype.card V)} {c : Nat}
    (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time c))
    {ell : ACLabel (goldilocksNode Q.params)} (hc : Q.trace.projAC.CallAt p c ell)
    (hcb : Q.trace.time c ≤ Q.deadline)
    {T : Time} (hcT : Q.trace.time c ≤ T)
    {B : Blk Q.params}
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ T → Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O' B)
    (hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s T →
      Compatible (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C B)
    (hhigh : B ∈ (Q.trace.state p c).fg.tree → Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state p c).fg.σ B.root).h)
    (hBt : B ∈ ell.frame.tree) :
    B ∈ ell.frame.viableTree ell.frame.tree ∨ ell.frame.Anc B ell.frame.F := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have srcAll := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  have hfr := srcAll.frame p c ell hpH (hcb.trans Q.deadline_bounded)
    (Compose.projAC_callAt.mp hc)
  rw [hfr] at hBt ⊢
  exact final_held_origin_viable_at_upTo Q hcover (hrun.time_nonneg c) hcb
    (fun _ hq => hrun.time_mono hq.le) hpH hcT hO1 hO2 hhigh hBt

set_option backward.isDefEq.respectTransparency false in
/-- At an honest proposal of slot `s + 1`, every stored high lock is the proposer's
own slot-`s` optimistic lock, which compares with an honest slot-`s` optimistic
lock on a descendant `D` of `O`. -/
private theorem final_optimistic_high_locks (Q : HealthyQueryAt S A V cfg M cap)
    {p : Fin (Fintype.card V)} {i s : Nat}
    (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i))
    {ell : ACLabel (goldilocksNode Q.params)} (hci : Q.trace.projAC.CallAt p i ell)
    (hcall : ell.call = .proposal) (hti : Q.trace.time i = Q.params.ts (s + 1 : Nat))
    (hib : Q.trace.time i ≤ Q.deadline) (hgs : AC.gbar Q.gst ≤ Q.params.ts s)
    {x : Fin (Fintype.card V)} {r : Nat} {D O : Blk Q.params}
    {CV : Set (AC.Vote (Fintype.card V))}
    (hx : Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r)) (hri : r < i)
    (hop : AC.OptimisticLockAt Q.trace.projAC x r s D CV)
    (hOD : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O D) :
    AC.HighLocksCompatible (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
      (Q.trace.projAC.state p i) (Q.trace.time i) s O := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hm := hac.localRun.time_mono
  have hU := hac.localRun.coherent
  have hPK := Simulation.projectedTrace_committeePAt S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have hsize := voteK_ncard S policy Q.run.2 Q.hn Q.valid
  have ht0 := hac.localRun.time_nonneg i
  have hΔ := Q.params.toParams.hΔ
  obtain ⟨-, -, -, -, -, hcs, -, -⟩ := final_native_regime Q hib
  have hsucc := AC.ts_succ s (sp := Q.params)
  have hr := hac.upTo ht0
  have hstate : (Q.trace.projAC.upTo (Q.trace.time i)).state p i =
      Q.trace.projAC.state p i := Trace.upTo_state _ p fun _ hk => hm hk.le
  apply AC.highLocksCompatible_iff.mpr
  intro lk hl _ hsl L hL hLr
  have hls := projected_proposal_locks_slot S policy Q.run.2 Q.hn Q.valid
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot) hac hPK hpH hci hcall hti
    (hcs _ ht0 le_rfl (s + 1) (by linarith) hti.ge) lk hl
  have heq : lk.slot = s := by omega
  rw [← hstate] at hl
  obtain ⟨O', hLO', k, CV', hopt⟩ := AC.proposal_high_lockU hr.localRun.toU hac.vstart hpH
    hti hl hsl hL hLr
  obtain ⟨hki, hopt⟩ := (AC.upTo_optimisticLockAt hm).mp hopt
  rw [heq] at hopt
  have hpk := hac.localRun.antitone hki hpH
  have hrt : Q.params.ts s ≤ Q.trace.time r := by
    obtain ⟨_, _, _, hslr, _⟩ := hop
    exact (AC.ts_le_iff_le_slot Q.params (hac.localRun.time_nonneg r) (s : Int)).mpr
      (by exact_mod_cast hslr.ge)
  have hmax : max (Q.trace.time k) (Q.trace.time r) ≤ Q.trace.time i :=
    max_le hki (hm hri.le)
  have hcmp := Compose.Growing.SleepyKernel.optimistic_sources_compatible_at hac hPK hsize
    hpk hx (hcs _ ((hac.localRun.time_nonneg r).trans (le_max_right _ _))
      hmax s hgs (hrt.trans (le_max_right _ _))) hopt hop
  rcases hcmp with h | h
  · exact AC.anc_total hU (hLO'.trans h) hOD
  · exact AC.anc_total hU hLO' (hOD.trans h)

set_option backward.isDefEq.respectTransparency false in
/-- **The shared batch and walk at the final query.** An arbitrary block `O` with a label
`l < u` after `c_z` is below the head of a bounded honest proposal of slot `u` when every
honest cast of a slot after `l` by the deadline extends `O`, `O` is compatible with the
proposer's finalized block, `O` is viable (or below the finalized root) once the proposal
frame holds it, and, at the adjacent label `l + 1 = u`, `O` is below an honest optimistic
write of label `l` before the proposal. No origin shape is assumed: high origins, healed
members and clean lock sources are instances. -/
theorem final_proposal_passes_core (Q : HealthyQueryAt S A V cfg M cap)
    {p : Fin (Fintype.card V)} {i u : Nat}
    (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i))
    {ell : ACLabel (goldilocksNode Q.params)}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))}
    {pay : AC.Payload (Fintype.card V)}
    (hci : Q.trace.projAC.CallAt p i ell) (hcall : ell.call = .proposal)
    (hd : (AC.acProposal Q.params (Q.trace.projAC.state p i) ell.frame
      (Q.trace.time i)).2 = some (d, pay))
    (hti : Q.trace.time i = Q.params.ts u) (hib : Q.trace.time i ≤ Q.deadline)
    {O : Blk Q.params} {l : Nat} (hlu : l < u)
    (hcutl : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts l)
    (hFO : Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) (Q.trace.state p i).fg.F O)
    (hviable : O ∈ ell.frame.tree →
      O ∈ ell.frame.viableTree ell.frame.tree ∨ ell.frame.Anc O ell.frame.F)
    (hvotes : ∀ z j e, Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC z j e → Q.trace.time j ≤ Q.deadline → l < e.msg.slot →
      AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg O)
    (hadj : l + 1 = u → ∃ x r D CV, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
      r < i ∧ AC.OptimisticLockAt Q.trace.projAC x r l D CV ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O D) :
    Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O d.head := by
  have hbh := Q.deadline_bounded
  have hrun := (Simulation.projectedTrace_goldilocksRun S _ Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hm := hrun.time_mono
  have ht0 := hrun.time_nonneg i
  have hac := projectedTrace_acRun S _ Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac.localRun.coherent
  have hPK := Simulation.projectedTrace_committeePAt S _ Q.run.2 Q.hn Q.valid Q.noCollision
  have hΔ := Q.params.toParams.hΔ
  obtain ⟨hpos, -, -, -⟩ := final_cutZ_snapshot Q
  have srcAll := Simulation.projectedTrace_sourceCalls S _ Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  obtain ⟨hhor, hnet, hboot, hawake, hf, hcs, hnr, -⟩ := final_native_regime Q hib
  have hfK : ∀ m : Nat, AC.gbar Q.gst ≤ Q.params.ts m → Q.params.ts m ≤ Q.trace.time i →
      2 * ((voteK S _ Q.run.2).committee m ∩
        {y | Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i)}ᶜ).ncard <
        Q.params.committeeSize :=
    fun m h1 h2 => hcs _ ht0 le_rfl m h1 h2
  obtain ⟨s, rfl⟩ : ∃ s, u = s + 1 := ⟨u - 1, by omega⟩
  have hsucc := AC.ts_succ s (sp := Q.params)
  have hcut : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts s :=
    hcutl.trans ((AC.ts_le_iff Q.params).mpr (by omega))
  have hsg : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s := by
    have := Healing.lt_cutZ Q.params Q.gst
    linarith
  have hgs : AC.gbar Q.gst ≤ Q.params.ts s := by linarith
  have hsi : Q.params.ts s ≤ Q.trace.time i := by rw [hti, hsucc]; linarith
  -- the proposal frame and its finalized root
  have hcp := (Trace.upTo_callAt Q.trace.projAC).mpr ⟨le_rfl, hci⟩
  obtain ⟨hPhi, hPhiU⟩ := AC.frameIn_of_callAt (hac.upTo ht0).localRun hpH hcp
  have hfr := srcAll.frame p i ell hpH (hib.trans hbh) (Compose.projAC_callAt.mp hci)
  have hF : ell.frame.F = (Q.trace.state p i).fg.F := by rw [hfr]; rfl
  have hFd : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) ell.frame.F d.head := by
    obtain ⟨hs, hh⟩ := Compose.acProposal_start_anc_head hPhi hd
    exact Anc.mono hPhiU ((hPhi.rooted.2 _ hs).trans hh)
  have hFOc := hFO
  rw [← hF] at hFOc
  rcases hFOc with hFO | hOF
  swap
  · exact hOF.trans hFd
  -- a held head above `O` places `O` in the proposal frame
  have hmem : ∀ R ∈ ell.frame.tree, Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O R → O ∈ ell.frame.tree :=
    fun R hRt hOR => Compose.mem_between hU hPhi hPhiU hPhi.rooted.1 hRt hFO hOR
  have hheldmem : ∀ v, AC.HeldAtProposal (Q.trace.projAC.state p i) ell.frame s v →
      ∀ R ∈ Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}),
      R.root = v.head → Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O R → O ∈ ell.frame.tree := by
    intro v hv R hRU hRr hOR
    obtain ⟨-, R', hR't, hR'r, -⟩ := AC.heldAtProposal_iff.mp hv
    obtain rfl : R' = R := hU.1 (hPhiU hR't) hRU (hR'r.trans hRr.symm)
    exact hmem R' hR't hOR
  have hviable' : O ∈ ell.frame.tree → O ∈ ell.frame.viableTree ell.frame.tree ∨
      Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O d.head := by
    intro hOt
    rcases hviable hOt with hV | hOF
    · exact Or.inl hV
    · exact Or.inr ((hOF.mono hPhiU).trans hFd)
  have hti' : Q.trace.time i = Q.params.ts (s + 1 : Nat) := hti
  by_cases hls : l < s
  · -- slot-`s` honest votes extend `O`: the batch argument
    have votes : ∀ z j e, Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time j) →
        AC.VoteAt Q.trace.projAC z j e → Q.trace.time j ≤ Q.deadline → e.msg.slot = s →
        AC.VoteExtends (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg O := by
      intro z j e hz hv hjb hes
      obtain ⟨ellz, hcz⟩ := hv
      exact hvotes z j e hz ⟨ellz, hcz⟩ hjb (by omega)
    obtain ⟨hhalf, hpool, hheld⟩ := Simulation.projectedTrace_proposal_receiving_services S
      _ Q.run.2 Q.hn Q.valid Q.noCollision hnet hhor hboot hawake hf hcs hnr hsg hpH
      hci hcall hti' le_rfl
    have hheldO : ∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time i) → ∀ j e,
        AC.VoteAt Q.trace.projAC z j e → Q.trace.time j ≤ Q.trace.time i → e.msg.slot = s →
        AC.HeldAtProposal (Q.trace.projAC.state p i) ell.frame s e.msg ∧
        AC.VoteExtends (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg O := by
      intro z hz j e hv hji hes
      have hext := votes z j e (hrun.antitone hji hz) hv (hji.trans hib) hes
      obtain ⟨R, hRU, hRr, hOR⟩ := id hext
      exact ⟨hheld d pay hd z hz j e hv hji hes R hRU hRr (hFO.trans hOR), hext⟩
    -- one honest slot-`s` vote is held, so `O` is in the frame
    have hOt : O ∈ ell.frame.tree := by
      have hpos' : 0 < (S.params (Model.pubOf Q.run.1) Q.hn).committeeSize := hpos
      obtain ⟨z, hz, j, e, hv, hes⟩ : Set.Nonempty _ :=
        Set.nonempty_of_ncard_ne_zero (fun h0 => by rw [h0] at hhalf; omega)
      obtain ⟨hji, hv⟩ := AC.upTo_voteAt.mp hv
      obtain ⟨hhv, R, hRU, hRr, hOR⟩ := hheldO z hz j e hv hji hes
      exact hheldmem _ hhv R hRU hRr hOR
    rcases hviable' hOt with hV | hdone
    swap
    · exact hdone
    have hhigh := projected_proposal_high_locks_compatible S _ Q.run.2 Q.hn Q.valid
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
      (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot) hac hPK hpH hci hcall hti'
      (hfK s hgs hsi) (hfK (s + 1) (by linarith) hti'.ge)
      (fun z j e hz hv hji hes => votes z j e hz hv (hji.trans hib) hes)
    have hs : (Q.trace.projAC.upTo (Q.trace.time i)).state p i = Q.trace.projAC.state p i :=
      Trace.upTo_state Q.trace.projAC p fun _ hk => hm hk.le
    have hdp : (AC.acProposal Q.params ((Q.trace.projAC.upTo (Q.trace.time i)).state p i)
        ell.frame ((Q.trace.projAC.upTo (Q.trace.time i)).time i)).2 = some (d, pay) := by
      rw [hs]
      exact hd
    refine AC.batch_proposal (hac.upTo ht0) (hfK s hgs hsi) hhalf ?_ hpH hcp
      (by rw [hs]; exact hpool) (AC.proposal_slot hti') hdp ⟨hOt, Or.inl hV⟩ ?_
      (by rw [hs]; exact hhigh)
    · intro z hz j e hv hes
      obtain ⟨hji, hv⟩ := AC.upTo_voteAt.mp hv
      exact (hheldO z hz j e hv hji hes).2
    · intro z hz j e hv hes
      obtain ⟨hji, hv⟩ := AC.upTo_voteAt.mp hv
      rw [hs]
      exact (hheldO z hz j e hv hji hes).1
  · -- the adjacent optimistic origin of slot `s`
    have hls : l = s := by omega
    subst hls
    obtain ⟨x, r, D, CV, hx, hri, hop, hOD⟩ := hadj rfl
    have hP : ∀ v ∈ CV, AC.HeldAtProposal (Q.trace.projAC.state p i) ell.frame l v ∧
        ∃ B ∈ Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}),
          B.root = v.head ∧ Anc (Q.trace.HonestBlocksAt
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O B := by
      intro v hv
      obtain ⟨hvs, ⟨k, hxk, hsend, hlo, hhi⟩, B, hB, hBr, hDB, hacc⟩ :=
        Healing.Growing.fastLock_writer_at hac.localRun hac.vstart hx (Or.inr hop) v hv
      refine ⟨Simulation.projectedTrace_heldAtProposal_of_historical_vote S _ Q.run.2
        Q.hn Q.valid Q.noCollision hnet hboot hgs (by linarith) hpH hci hcall hti' hd hvs
        hxk hsend hlo hhi hB hBr (hFO.trans (hOD.trans hDB)) ?_, B, hB, hBr, hOD.trans hDB⟩
      rcases hacc with hg | ⟨q, hq, hacc, hqt⟩
      · exact Or.inl hg
      · exact Or.inr ⟨x, q, hq, hacc, hqt⟩
    have hOt : O ∈ ell.frame.tree := by
      obtain ⟨v, hv⟩ := Healing.fastLock_counted_nonempty hpos (Or.inr hop)
      obtain ⟨hhv, B, hB, hBr, hOB⟩ := hP v hv
      exact hheldmem v hhv B hB hBr hOB
    rcases hviable' hOt with hV | hdone
    swap
    · exact hdone
    exact AC.Growing.ProposalSources.optimistic_first_proposal_anc_at hac hPK
      (voteK_ncard S _ Q.run.2 Q.hn Q.valid l) (hfK l hgs hsi) hx hop hOD hpH hci
      (AC.proposal_slot hti') hd ⟨hOt, Or.inl hV⟩ (fun v hv => (hP v hv).1)
      (final_optimistic_high_locks Q hpH hci hcall hti' hib hgs hx hri hop hOD)


/-- Every earlier bounded high origin is below a bounded honest proposal head,
natively and without a frame window. R1 and R2 come from the quarantine or the
high-source cover; native proposal chronology replaces the stock drain-protected
lock sources, so neither the reset nor a drain bound is needed beyond the cover. -/
theorem final_high_origin_below_proposal_head_of_cover
    (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {p : Fin (Fintype.card V)} {i u : Nat}
    (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i))
    {ell : ACLabel (goldilocksNode Q.params)}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))}
    {pay : AC.Payload (Fintype.card V)}
    (hci : Q.trace.projAC.CallAt p i ell) (hcall : ell.call = .proposal)
    (hd : (AC.acProposal Q.params (Q.trace.projAC.state p i) ell.frame
      (Q.trace.time i)).2 = some (d, pay))
    (hti : Q.trace.time i = Q.params.ts u) (hib : Q.trace.time i ≤ Q.deadline) :
    ∀ O, (∃ x r l, Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x r l O ∧
        Q.trace.time r < Q.params.ts u) →
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
        O d.head := by
  rintro O ⟨x, r, l, ho, hrt⟩
  have hbh := Q.deadline_bounded
  have hrun := (Simulation.projectedTrace_goldilocksRun S _ Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hm := hrun.time_mono
  have ht0 := hrun.time_nonneg i
  have hac := projectedTrace_acRun S _ Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac.localRun.coherent
  have hPK := Simulation.projectedTrace_committeePAt S _ Q.run.2 Q.hn Q.valid Q.noCollision
  have hΔ := Q.params.toParams.hΔ
  obtain ⟨hpos, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S _ Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have srcAll := Simulation.projectedTrace_sourceCalls S _ Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  obtain ⟨hhor, hnet, hboot, hawake, hf, hcs, hnr, -⟩ := final_native_regime Q hib
  have hfK : ∀ m : Nat, AC.gbar Q.gst ≤ Q.params.ts m → Q.params.ts m ≤ Q.trace.time i →
      2 * ((voteK S _ Q.run.2).committee m ∩
        {y | Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i)}ᶜ).ncard <
        Q.params.committeeSize :=
    fun m h1 h2 => hcs _ ht0 le_rfl m h1 h2
  have hri : r < i := by
    by_contra hn
    have ht := hm (Nat.le_of_not_gt hn)
    rw [hti] at ht
    exact (not_lt_of_ge ht) hrt
  have hrb : Q.trace.time r ≤ Q.deadline := (hm hri.le).trans hib
  have hcutl := Generic.selected_origin_cutZ_le_label_geometry Gall srcAll hrun hac hpos ho
    (hrb.trans hbh) hz0 (hzd.trans hbh) hsnap
  have hgl : AC.gbar Q.gst ≤ Q.params.ts l := Healing.gbar_le_of_cutZ_le Q.params hcutl
  obtain ⟨ellx, D, CV, -, hfl, hOD⟩ := Generic.selected_highOrigin_raw_head_at Gall srcAll hrun
    ho (hrb.trans hbh)
  have hx : Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r) :=
    hrun.antitone (le_max_right _ _) ho.1
  -- the origin label is before the proposal's slot
  have hlu : l < u := by
    rcases hfl with ⟨ellR, C, ⟨-, -, htR, -⟩, -⟩ | hop
    · have htR' : Q.trace.time r = Q.params.ts l + 6 * Q.params.Δ := htR
      exact_mod_cast (AC.ts_lt_iff Q.params).mp
        (show Q.params.ts l < Q.params.ts u by linarith)
    · obtain ⟨-, -, -, hsl, -⟩ := id hop
      change Q.params.slot (Q.trace.time r) = l at hsl
      have hts : Q.params.ts l ≤ Q.trace.time r :=
        (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg r) l).mpr (by exact_mod_cast hsl.ge)
      have hle : l ≤ u := by
        exact_mod_cast (AC.ts_le_iff Q.params).mp (hts.trans (hrt.le))
      rcases hle.lt_or_eq with h | rfl
      · exact h
      · exact (projected_proposal_no_optimistic S _ Q.run.2 Q.hn Q.valid
          (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
          (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot) hac hPK hci hcall hti
          (hfK l hgl hti.ge) x r hx hri D CV hop).elim
  have hO1 : ∀ z r' l' O', Healing.Growing.HighOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r' l' O' →
      Q.trace.time r' ≤ Q.deadline → Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O' O :=
    fun _ _ _ _ hO' hr' => (final_high_origin_votes_of_cover Q hcover).2 hO' hr' ho hrb
  have hO2 : Healing.Growing.HighSourceCover Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline →
      Compatible (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C O :=
    fun hc C s hC => hc.s1 C s O l hC (Compose.Growing.HealedOrigin.of_high hrb ho)
  apply final_proposal_passes_core Q hpH hci hcall hd hti hib hlu hcutl
  · exact final_finalized_compatible Q hcover hpH hib
        (fun z r l O' ho hr => hO1 z r l O' ho (hr.trans hib))
        (fun hc C s hC _ => hO2 hc C s hC) fun hlow =>
      Generic.selected_low_finalized_below_origin_geometry Gall srcAll hrun
        (nativeChainAccountabilityFacts S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
          Q.observationBudget _) ht0 (hib.trans hbh) (fun _ hq => hm hq.le) hpH hlow ho
          (hrb.trans hbh)
  · exact final_held_origin_viable Q hcover hpH hci hib hO1 hO2 fun hOs =>
      Generic.selected_high_of_ancestor_geometry Gall srcAll hrun ho (hrb.trans hbh) ht0
        (hib.trans hbh) (fun _ hq => hm hq.le) hpH hOs .refl
  · intro z j e hz hv hjb hl
    obtain ⟨ellz, hcz⟩ := hv
    exact (final_high_origin_votes_of_cover Q hcover).1 j hjb x r l O ho hrb z ellz e hz hcz hl
  · intro hlu1
    rcases hfl with ⟨ellR, C, ⟨-, -, htR, -⟩, -⟩ | hop
    · have htR' : Q.trace.time r = Q.params.ts l + 6 * Q.params.Δ := htR
      have hsucc := AC.ts_succ l (sp := Q.params)
      rw [← hlu1, hsucc] at hrt
      linarith
    · exact ⟨x, r, D, CV, hx, hri, hop, hOD⟩


set_option backward.isDefEq.respectTransparency false in
/-- A healed member written before a bounded honest proposal, with a strictly earlier
label, is below the proposal head. The reset seed bounds the member's label after `c_z`
and is compared with the member by S1: a member below the seed passes with the seed
(the kernel); a member above it is high, and passes the shared batch and walk with S2
for its later votes and its own optimistic write at the adjacent label. -/
theorem final_healed_member_below_proposal_head (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.HighSourceCover Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a)
    {p : Fin (Fintype.card V)} {i u : Nat}
    (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    {ell : ACLabel (goldilocksNode Q.params)}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))}
    {pay : AC.Payload (Fintype.card V)}
    (hci : Q.trace.projAC.CallAt p i ell) (hcall : ell.call = .proposal)
    (hd : (AC.acProposal Q.params (Q.trace.projAC.state p i) ell.frame
      (Q.trace.time i)).2 = some (d, pay))
    (hti : Q.trace.time i = Q.params.ts u) (hib : Q.trace.time i ≤ Q.deadline)
    {C : Blk Q.params} {s : Nat}
    (hmember : Healing.Growing.HealedMemberBefore Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline C s i)
    (hs : s < u) :
    Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
      C d.head := by
  have hbh := Q.deadline_bounded
  have hrun := (Simulation.projectedTrace_goldilocksRun S _ Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hm := hrun.time_mono
  have ht0 := hrun.time_nonneg i
  have hac := projectedTrace_acRun S _ Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hΔ := Q.params.toParams.hΔ
  obtain ⟨hpos, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S _ Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have srcAll := Simulation.projectedTrace_sourceCalls S _ Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  have pairing := Simulation.nativeEventLabels_eventPairing S _ Q.run.2 Q.hn Q.trace
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
  -- the reset seed, written before the proposal
  have ha0 : 0 ≤ a := by
    obtain ⟨⟨_, k, _, _, _, _, hk⟩, _⟩ := ha
    exact hk ▸ hrun.time_nonneg k
  have haT : a < Q.params.ts u := (Healing.lt_drainTime (sp := Q.params) ha0).trans_le hR
  have had : a ≤ Q.deadline := haT.le.trans (hti ▸ hib)
  obtain ⟨x₀, r₀, m₀, S₀, hS, hr₀a, hm₀⟩ := Generic.selected_reset_seed_of_geometry Gall srcAll
    pairing hrun hac.localRun hac.vstart hz0 (hzd.trans hbh) hsnap ha (had.trans hbh) hqa
  have hS₀b : Q.trace.time r₀ ≤ Q.deadline := hr₀a.trans had
  have hcutS := Generic.selected_origin_cutZ_le_label_geometry Gall srcAll hrun hac hpos hS
    (hS₀b.trans hbh) hz0 (hzd.trans hbh) hsnap
  have hCm := hmember.healedOrigin
  -- update-based writes before the proposal have a label at least two slots earlier
  have update_early : ∀ {x r ell'}, r < i → AC.UpdateAt Q.trace.projAC x r s ell' →
      s + 1 ≠ u := by
    intro x r ell' hri hu hsu
    have ht : Q.trace.time r = Q.params.ts s + 6 * Q.params.Δ := hu.2.2.1
    have hle := hm hri.le
    rw [hti, ht, ← hsu, AC.ts_succ s] at hle
    linarith
  have main : Healing.Growing.healedLockFloor Q.params a ≤ s →
      (s + 1 = u → ∃ x r D CV, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
        r < i ∧ AC.OptimisticLockAt Q.trace.projAC x r s D CV ∧ Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C D) →
      Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C d.head := by
    intro hfloor hadj
    have hfl : Healing.Growing.healedLockFloor Q.params a =
        Q.params.slot a + 3 + Q.params.k + 2 := by
      change Healing.cleanLabel Q.params a + Q.params.k + 2 = _
      rw [Healing.cleanLabel_eq]
    have hm₀' : m₀ ≤ Q.params.slot a := hm₀
    have hsa : Q.params.slot a < s := by omega
    have hcut : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts s :=
      hcutS.trans ((AC.ts_le_iff Q.params).mpr (by omega))
    rcases hcover.s1 C s S₀ m₀ hCm (Compose.Growing.HealedOrigin.of_high hS₀b hS) with
      hCS | hSC
    · exact hCS.trans (final_high_origin_below_proposal_head_of_cover Q (Or.inr hcover) hpH
        hci hcall hd hti hib S₀ ⟨x₀, r₀, m₀, hS, hr₀a.trans_lt haT⟩)
    have hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
        Q.trace.time r ≤ Q.deadline → Compatible (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O' C :=
      fun _ _ l _ hO' hr' => hcover.s1 _ l C s (Compose.Growing.HealedOrigin.of_high hr' hO')
        hCm
    have hO2 : Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C' s',
        Compose.Growing.HealedOrigin Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
          (Healing.Growing.healedLockFloor Q.params a)
          (Healing.Growing.healedOriginFloor Q.params a) C' s' Q.deadline →
        Compatible (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C' C :=
      fun hc C' s' hC' => hc.s1 C' s' C s hC' hCm
    apply final_proposal_passes_core Q hpH hci hcall hd hti hib hs hcut
    · exact final_finalized_compatible Q (Or.inr hcover) hpH hib
        (fun z r l O' ho hr => hO1 z r l O' ho (hr.trans hib))
        (fun hc C s hC _ => hO2 hc C s hC) fun hlow =>
        (Generic.selected_low_finalized_below_origin_geometry Gall srcAll hrun
          (nativeChainAccountabilityFacts S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
            Q.observationBudget _) ht0 (hib.trans hbh) (fun _ hq => hm hq.le) hpH hlow hS
            (hS₀b.trans hbh)).trans hSC
    · exact final_held_origin_viable Q (Or.inr hcover) hpH hci hib hO1 hO2 fun hCs =>
        Generic.selected_high_of_ancestor_geometry Gall srcAll hrun hS (hS₀b.trans hbh) ht0
          (hib.trans hbh) (fun _ hq => hm hq.le) hpH hCs hSC
    · intro z j e hz hv hjb hl
      exact hcover.s2 C s hCm z j e (Compose.Growing.hVoteAt_iff.2 ⟨hz, hv⟩) hjb hl
    · exact hadj
  rcases Healing.Growing.healedMemberBefore_iff.1 hmember with
      ⟨hfloor, x, r, CV, hri, hx, -, hres | hop⟩ |
      ⟨hfloor, x, r, hri, hx, -, hfast | hslow⟩ | ⟨x, r, hri, hrb, ho⟩
  · obtain ⟨ell', hu, -, -⟩ := hres
    refine main ?_ fun h => absurd h (update_early hri hu)
    have := Q.params.two_le_k
    have hfo : Healing.Growing.healedOriginFloor Q.params a =
        Healing.Growing.healedLockFloor Q.params a + Q.params.k - 1 := rfl
    have hf' : Healing.Growing.healedOriginFloor Q.params a ≤ s := hfloor
    omega
  · refine main ?_ fun _ => ⟨x, r, C, CV, hx, hri, hop, .refl⟩
    have := Q.params.two_le_k
    have hfo : Healing.Growing.healedOriginFloor Q.params a =
        Healing.Growing.healedLockFloor Q.params a + Q.params.k - 1 := rfl
    have hf' : Healing.Growing.healedOriginFloor Q.params a ≤ s := hfloor
    omega
  · obtain ⟨CV, hupd | hop⟩ := hfast
    · obtain ⟨ell', D, hu, -⟩ := hupd
      exact main hfloor fun h => absurd h (update_early hri hu)
    · exact main hfloor fun _ => ⟨x, r, C, CV, hx, hri, hop, .refl⟩
  · obtain ⟨ell', D, hu, -⟩ := hslow
    exact main hfloor fun h => absurd h (update_early hri hu)
  · -- a high origin written before the proposal: the kernel
    refine final_high_origin_below_proposal_head_of_cover Q (Or.inr hcover) hpH hci hcall hd
      hti hib C ⟨x, r, s, ho, ?_⟩
    obtain ⟨CV, ell', D, -, hf, -⟩ := ho.2.2.1
    rcases hf with ⟨ell'', E, hu, -⟩ | ⟨ell'', A', -, hsl, -⟩
    · have ht : Q.trace.time r = Q.params.ts s + 6 * Q.params.Δ := hu.2.2.1
      have hsu : s + 2 ≤ u := by
        have := update_early hri hu
        omega
      have hslots := (AC.ts_le_iff Q.params).mpr (show (s : Int) + 2 ≤ u by omega)
      simp only [AC.ACParams.ts] at hslots ht ⊢
      linarith
    · by_contra h
      have h2 : (u : Int) ≤ (Q.params.slot (Q.trace.time r) : Int) :=
        (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg r) u).mp (not_lt.mp h)
      have hsl' : Q.params.slot (Q.trace.time r) = s := hsl
      omega

end Consensus.Goldilocks.Dynasty.FinalProgress
end
