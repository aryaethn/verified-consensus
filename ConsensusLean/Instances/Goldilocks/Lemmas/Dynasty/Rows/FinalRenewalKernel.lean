module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SourceCoverDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.RenewalEscape
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OriginSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProposalPasses
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalUnanimousFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalLockReport
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWarmPropagation
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRenewalSupply
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectionPool
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.CallLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativePostDrainNext
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ChainAccountability
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftHonestRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSync
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeHealthyPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeVoteLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDriven
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.UnanimousNextCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedLowFinal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedHigherReport
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Post-drain renewal after a unanimous slot, natively

After a unanimous post-drain slot `u` with head `P`, every honest vote of every later slot by a
horizon extends `P`, and every honest update of a later slot is fast on a block above `P`, unless
a node honest at its report and at `c_z` has reported a strictly higher descendant of `P` by then
(`HigherReportBy`). The slot step compares finality and viability at each cast with the earlier
writes: those labelled up to `u` are below `P`; a later one has an honest supporting vote at or
before the write, of a slot whose votes already extend `P`. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- **A held high target is viable, or an earlier strictly higher report extends it.** At a
bounded honest cut, a held target of height above `H_z`, compatible with every high origin
written before the cut and, under the cover, every healed member below an earlier result or
optimistic write labelled at most the cut's slot, is viable in the store, or a node honest at
the horizon reported before the cut a held block above it, strictly higher in its store. A
lower target is below a held entry of height `hmax - 1`, a tight one below `J`; either entry is
the target of an honest row, whose signer reported higher first. -/
theorem final_held_viable_or_higher_report (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {p : Fin (Fintype.card V)} {c : Nat}
    (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time c))
    (hcb : Q.trace.time c ≤ Q.deadline)
    {B : Blk Q.params}
    (hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      r < c → Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O' B)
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
      Compatible (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C B)
    (hBh : Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state p c).fg.σ B.root).h)
    (hBs : B ∈ (Q.trace.state p c).fg.tree) :
    (Q.trace.state p c).fg.IsViable B ∨
      ∃ z r e C, Q.run.2.key z ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧ r < c ∧
        AC.ToFGAt Q.trace.projAC z r e C ∧ C ∈ (Q.trace.state z r).fg.tree ∧
        Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B C ∧
        ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ C.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hbh := Q.deadline_bounded
  have hR := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have hrun := hR.toLocalRun
  have hU := (projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl
    Q.noCollision).localRun.coherent
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have srcAll := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have ht := hrun.time_nonneg c
  have hle : ∀ q < c, Q.trace.time q ≤ Q.trace.time c := fun _ hq => hrun.time_mono hq.le
  have hcb' := hcb.trans hbh
  have hsub : (Q.trace.state p c).fg.tree ⊆ Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    fun _ h => ⟨p, c, Q.trace.time c, ht, hle, hpH, h⟩
  have hanc : ∀ {X Y : Blk Q.params}, Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) X Y →
      Y ∈ (Q.trace.state p c).fg.tree → (Q.trace.state p c).fg.Anc X Y :=
    fun h hY => Gall.lift_anc p c _ ht hcb' hle hpH _ _ h hY
  -- an entry strictly above `B` and the target of a held honest row gives the report
  have report : ∀ {E W : Blk Q.params}, E ∈ (Q.trace.state p c).fg.tree →
      W ∈ (Q.trace.state p c).fg.tree → (Q.trace.state p c).fg.Anc E W →
      ((Q.trace.state p c).fg.σ E.root).Th = E.root →
      ((Q.trace.state p c).fg.σ E.root).h < ((Q.trace.state p c).fg.σ W.root).h →
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B E →
      B ≠ E →
      ∃ z r e C, Q.run.2.key z ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧ r < c ∧
        AC.ToFGAt Q.trace.projAC z r e C ∧ C ∈ (Q.trace.state z r).fg.tree ∧
        Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B C ∧
        ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ C.root).h := by
    intro E W hE hW hEW hET hlt hBE hne
    obtain ⟨X, hX, att, ha, hav, -, haT⟩ := native_left_honest_row S (cfg.policies M) Q.run
      Q.hn Q.valid Q.observationBudget.1 p c (Q.trace.time c) ht
      (fun q hq => by simpa only [projectedTrace_time] using hle q hq) hpH hW hEW hlt
    have havh : Q.run.2.key att.val ∉ Q.run.2.faultyAt Q.run.2.horizon := hav
    obtain ⟨q, hqc, hs, hvq, -, -, -⟩ := Generic.selected_observed_row_entry_of_geometry Gall
      srcAll hU hr ht hcb' le_rfl hle hpH hE hX ha (haT.trans hET) havh
    have hqh : Q.trace.time q ≤ Q.run.2.horizon := (hle q hqc).trans hcb'
    obtain ⟨i, hiq, hti, D, hrep, hDt, hBD, hlt'⟩ := Generic.selected_report_above_signed_target
      Gall srcAll hr hU hvq hqh hs (hsub hE) (haT.trans hET) hBE hne
    obtain ⟨e, hto⟩ := (Generic.reportAt_iff_toFGAtWith hR (hti ▸ hvq)).mp hrep
    refine ⟨att.val, i, e, D, ?_, hiq.trans hqc, hto, hDt, hBD, hlt'⟩
    intro hf
    exact havh (Q.run.2.faultyAt_mono (max_le ((final_cutZ_snapshot Q).2.2.1.trans hbh)
      ((hrun.time_mono (hiq.trans hqc).le).trans hcb')) hf)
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
      final_entry_compatible_before Q hcover ht hcb hle hpH hE hW hEW hET hEh hlt hO1 hO2
  obtain ⟨-, hJm, -, ⟨Bj, hBj, hBjJ, hBjhj⟩, -, ⟨C, hC, hCh⟩, -⟩ :=
    Gall.cache p c _ ht hcb' hle hpH
  have hjm := Gall.hj_lt_hmax p c _ ht hcb' hle hpH
  by_cases hm : (Q.trace.state p c).fg.hmax ≤ ((Q.trace.state p c).fg.σ B.root).h
  · exact Or.inl (Or.inl hm)
  by_cases hlow : ((Q.trace.state p c).fg.σ B.root).h + 2 ≤ (Q.trace.state p c).fg.hmax
  · obtain ⟨E, hE, hEC, hEh, hET⟩ := Gall.entry_at_height p c _ ht hcb' hle hpH C hC
      ((Q.trace.state p c).fg.hmax - 1) (by omega) (by omega)
    have hBE : Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B E := by
      rcases hcmp hE hC hET (by omega) hEC (by omega) with h | h
      · have := (Gall.height p c _ ht hcb' hle hpH E B (hanc h hBs)).1
        omega
      · exact h
    refine Or.inr (report hE hC hEC hET (by omega) hBE ?_)
    rintro rfl
    omega
  have hBm : ((Q.trace.state p c).fg.σ B.root).h + 1 = (Q.trace.state p c).fg.hmax := by
    omega
  by_cases hgap : (Q.trace.state p c).fg.hj + 1 < (Q.trace.state p c).fg.hmax
  · exact Or.inl (Or.inr ⟨hBm, Or.inl hgap⟩)
  obtain ⟨EJ, hEJ, hEJr, hEJB, hcase⟩ := Gall.J_entry p c _ ht hcb' hle hpH Bj hBj
  obtain rfl : EJ = (Q.trace.state p c).fg.J :=
    hU.1 (hsub hEJ) (hsub hJm) (hEJr.trans hBjJ)
  rcases hcase with ⟨hg, -⟩ | ⟨hJh, hJT⟩
  · refine Or.inl (Or.inr ⟨hBm, Or.inr ?_⟩)
    rw [hg]
    exact (Gall.genesis p c _ ht hcb' hle hpH).2.2.2.2 B hBs
  have hJlt : ((Q.trace.state p c).fg.σ (Q.trace.state p c).fg.J.root).h <
      ((Q.trace.state p c).fg.σ Bj.root).h := by
    have := (Gall.chain p c _ ht hcb' hle hpH Bj hBj).2.1
    omega
  rcases hcmp hJm hBj hJT (by omega) hEJB hJlt with h | h
  · exact Or.inl (Or.inr ⟨hBm, Or.inr (hanc h hBs)⟩)
  · by_cases he : B = (Q.trace.state p c).fg.J
    · exact Or.inl (Or.inr ⟨hBm, Or.inr (he ▸ .refl)⟩)
    exact Or.inr (report hJm hBj hEJB hJT hJlt h he)

/-- An honest vote is cast by one delay into its slot. -/
private theorem final_vote_time_le (Q : HealthyQueryAt S A V cfg M cap)
    {x : Fin (Fintype.card V)} {q : Nat} {e : AC.Em Q.params (List (FG.Att (Fintype.card V)))}
    (hx : Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time q))
    (hv : AC.VoteAt Q.trace.projAC x q e) :
    Q.trace.time q ≤ Q.params.ts e.msg.slot + Q.params.Δ := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hrj := (hac.upTo (hac.localRun.time_nonneg q)).localRun
  obtain ⟨ellx, hcx, hex⟩ := hv
  have hcx' : AC.CastAt (Q.trace.projAC.upTo (Q.trace.time q)) x q ellx e :=
    ⟨(Trace.upTo_callAt _).mpr ⟨le_rfl, hcx⟩, hex⟩
  have hvt := AC.vote_time_leU hrj.toU hx ⟨ellx, hcx'⟩
  have hsl := (AC.castAt_specU hrj.toU hx hcx').2.1
  change Q.trace.time q ≤ Q.params.ts (Q.params.slot (Q.trace.time q)) + Q.params.Δ at hvt
  change e.msg.slot = Q.params.slot (Q.trace.time q) at hsl
  rwa [hsl]

/-- Two blocks extended by one honest vote compare. -/
private theorem final_compatible_of_vote (Q : HealthyQueryAt S A V cfg M cap)
    {e : AC.Em Q.params (List (FG.Att (Fintype.card V)))} {X Y : Blk Q.params}
    (hX : AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg X)
    (hY : AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg Y) :
    Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) X Y := by
  have hU := (projectedTrace_acRun S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn
    Q.valid rfl Q.noCollision).localRun.coherent
  obtain ⟨Hd, hHd, he, hXH⟩ := hX
  obtain ⟨Hd', hHd', he', hYH⟩ := hY
  obtain rfl : Hd' = Hd := hU.1 hHd' hHd (he'.trans he.symm)
  exact AC.anc_total hU hXH hYH

set_option backward.isDefEq.respectTransparency false in
/-- **A source write compares with a block its label's earlier votes extend.** A bounded honest
result (with `D` below its block) or optimistic write of label `l`, after `c_z`, compares with
`P` when every honest vote of slot `l` at a cut up to the write extends `P`: the write's honest
supporter votes before it, on a head above `D`. -/
theorem final_source_compatible_of_votes (Q : HealthyQueryAt S A V cfg M cap)
    {x : Fin (Fintype.card V)} {r l : Nat} {D P : Blk Q.params}
    (hx : Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r))
    (hrd : Q.trace.time r ≤ Q.deadline)
    (hcut : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts l)
    (hsrc : (∃ C CV, AC.ResultAt Q.trace.projAC x r l C CV ∧ Anc (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) D C) ∨
      ∃ CV, AC.OptimisticLockAt Q.trace.projAC x r l D CV)
    (hv : ∀ z q e, q ≤ r → Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time q) →
      AC.VoteAt Q.trace.projAC z q e → e.msg.slot = l → AC.VoteExtends (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg P) :
    Compatible (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) D P := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hK := native_committeeFacts S policy Q.run.2 Q.hn Q.valid Q.noCollision
  obtain ⟨hpos, -⟩ := final_cutZ_snapshot Q
  rcases hsrc with ⟨C, CV, hres, hDC⟩ | ⟨CV, hop⟩
  · obtain ⟨z, q, e, hz, -, hvq, hes, hDe⟩ := final_slot_source_supporter Q hx hrd hcut
      (Or.inl ⟨C, CV, hres, hDC⟩)
    obtain ⟨ell, hu, -⟩ := hres
    have htr : Q.trace.time r = Q.params.ts l + 6 * Q.params.Δ := hu.2.2.1
    have hqt := final_vote_time_le Q hz hvq
    rw [hes] at hqt
    have hqr : q ≤ r := le_of_lt (lt_of_not_ge fun h => by
      have := hrun.time_mono h
      linarith)
    exact final_compatible_of_vote Q hDe (hv z q e hqr hz hvq hes)
  · have hsl : Q.params.slot (Q.trace.time r) = l := by
      obtain ⟨-, -, -, hsl, -⟩ := id hop
      exact hsl
    have hstart : Q.params.ts l ≤ Q.trace.time r :=
      (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg r) (l : Int)).mpr
        (by exact_mod_cast hsl.ge)
    obtain ⟨-, -, -, -, -, hcs', -, -⟩ := final_native_regime Q hrd
    have hf := hcs' _ (hrun.time_nonneg r) le_rfl l
      (Healing.gbar_le_of_cutZ_le Q.params hcut) hstart
    obtain ⟨z, q, e, hqr, hz, hvq, hes, hDe⟩ :=
      Compose.Growing.SleepyKernel.optimistic_supporter_le_at hac hK.hP hpos hx hf hop
    exact final_compatible_of_vote Q hDe (hv z q e hqr hz hvq hes)

set_option backward.isDefEq.respectTransparency false in
/-- After a reset draining before slot `u + 1`, the reset is by the deadline and every label
after `u` starts after `c_z`: the reset seed's label bounds `c_z`. -/
private theorem final_label_cutZ (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts (u + 1 : Nat))
    (hub : Q.params.ts u + Q.params.Δ ≤ Q.deadline) :
    a ≤ Q.deadline ∧
      ∀ l, u + 1 ≤ l → Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts l := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have G : Generic.HeldStoreGeometry Q.deadline Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.deadline
  have pairing := Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn Q.trace
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
  obtain ⟨hpos, hz0, hzd, c₀, hsnap⟩ := final_cutZ_snapshot Q
  have ha0 : 0 ≤ a := by
    obtain ⟨⟨_, i, _, _, _, _, hi⟩, _⟩ := hreset
    exact hi ▸ hrun.time_nonneg i
  have hau : a < Q.params.ts (u + 1 : Nat) :=
    (Healing.lt_drainTime (sp := Q.params) ha0).trans_le hR
  have hsa' : Q.params.slot a < u := by
    have hR' := hR
    rw [Healing.drainTime_eq] at hR'
    have := (AC.ts_le_iff Q.params).mp hR'
    push_cast at this
    have := Q.params.two_le_k
    omega
  have hats : a < Q.params.ts (Q.params.slot a + 1 : Nat) := lt_of_not_ge fun h => by
    have := (AC.ts_le_iff_le_slot Q.params ha0 _).mp h
    push_cast at this
    omega
  have had : a ≤ Q.deadline := by
    have := (AC.ts_le_iff Q.params).mpr (show ((Q.params.slot a + 1 : Nat) : Int) ≤ u by omega)
    linarith
  obtain ⟨x₀, r₀, m₀, S₀, hS, hr₀a, hm₀⟩ := Generic.selected_reset_seed_of_geometry G src
    pairing hrun hac.localRun hac.vstart hz0 hzd hsnap hreset had
    (final_reset_quarantine Q hcover ha0 had)
  have hcutS := Generic.selected_origin_cutZ_le_label_geometry G src hrun hac hpos hS
    (hr₀a.trans had) hz0 hzd hsnap
  have hsa : Q.params.slot a ≤ u := by
    have := (AC.ts_le_iff_le_slot Q.params ha0 ((u + 1 : Nat) : Int)).not.mp (not_le.mpr hau)
    push_cast at this
    omega
  have hm₀' : m₀ ≤ Q.params.slot a := hm₀
  have hcut : ∀ l, u + 1 ≤ l → Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts l :=
    fun l hl => hcutS.trans ((AC.ts_le_iff Q.params).mpr (by exact_mod_cast (by omega : m₀ ≤ l)))
  exact ⟨had, hcut⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The earlier writes at a cut compare with the unanimous head.** At a cut `c` by a horizon
`T`, in a slot at most `m + 1`, when the honest votes of the slots `u + 1 … m` by `T` and those of
slot `m + 1` before `c` extend the unanimous post-drain head `P`, every high origin written before
`c` and, under the cover, every healed member below a result or optimistic write before `c`
labelled at most the cut's slot compares with `P`. A write labelled up to `u` is below `P`; a later
one has an honest supporting vote of its label extending its block, cast before the write. -/
private theorem final_renewal_compare (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} {P : Blk Q.params} (hP : P ∈ Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ Q.deadline →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts (u + 1 : Nat))
    (hub : Q.params.ts u + Q.params.Δ ≤ Q.deadline)
    {m : Nat} {T : Time} (hTd : T ≤ Q.deadline)
    (hprev : ∀ s, u + 1 ≤ s → s ≤ m → ∀ x q e, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time q) →
      AC.VoteAt Q.trace.projAC x q e → Q.trace.time q ≤ T → e.msg.slot = s →
      AC.VoteExtends (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg P)
    {c : Nat} (hcT : Q.trace.time c ≤ T) (hcs : Q.params.slot (Q.trace.time c) ≤ m + 1)
    (hcur : ∀ x q e, q < c → Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time q) →
      AC.VoteAt Q.trace.projAC x q e → e.msg.slot = m + 1 →
      AC.VoteExtends (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg P) :
    (∀ (x : Fin (Fintype.card V)) r l (D : Blk Q.params), r < c →
      Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r) → u + 1 ≤ l →
      ((∃ C CV, AC.ResultAt Q.trace.projAC x r l C CV ∧ Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) D C) ∨
        ∃ CV, AC.OptimisticLockAt Q.trace.projAC x r l D CV) →
      Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) D P) ∧
    (∀ z r l O', Healing.Growing.HighOrigin Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      r < c → Compatible (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' P) ∧
    (Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline →
      ∀ C l (x : Fin (Fintype.card V)) w O' OV, w < c →
      Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time w) →
      Compose.Growing.HealedOrigin Q.trace (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C l (Q.trace.time w) →
      (AC.ResultAt Q.trace.projAC x w l O' OV ∨ AC.OptimisticLockAt Q.trace.projAC x w l O' OV) →
      Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C O' →
      l ≤ Q.params.slot (Q.trace.time c) →
      Compatible (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C P) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hm := hrun.time_mono
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac.localRun.coherent
  have hK := native_committeeFacts S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have G : Generic.HeldStoreGeometry Q.deadline Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.deadline
  have pairing := Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn Q.trace
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
  obtain ⟨hpos, hz0, hzd, c₀, hsnap⟩ := final_cutZ_snapshot Q
  have hsucc := AC.ts_succ u (sp := Q.params)
  have hcd : Q.trace.time c ≤ Q.deadline := hcT.trans hTd
  have hc0 := hrun.time_nonneg c
  obtain ⟨had, hcut⟩ := final_label_cutZ Q hreset hcover hR hub
  have hcm : Q.trace.time c < Q.params.ts (m + 2 : Nat) := lt_of_not_ge fun h => by
    have := (AC.ts_le_iff_le_slot Q.params hc0 ((m + 2 : Nat) : Int)).mp h
    change ((m + 2 : Nat) : Int) ≤ (Q.params.slot (Q.trace.time c) : Int) at this
    omega
  -- a result or optimistic write of a label after `u`, before `c`, compares with `P`
  have source : ∀ (x : Fin (Fintype.card V)) r l (D : Blk Q.params), r < c →
      Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r) → u + 1 ≤ l →
      ((∃ C CV, AC.ResultAt Q.trace.projAC x r l C CV ∧ Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) D C) ∨
        ∃ CV, AC.OptimisticLockAt Q.trace.projAC x r l D CV) →
      Compatible (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) D P := by
    intro x r l D hrc hx hl hsrc
    have hrc' := hm hrc.le
    have hlc : l ≤ m + 1 := by
      have hsl : Q.params.ts l ≤ Q.trace.time r := by
        rcases hsrc with ⟨C, CV, ⟨ell, hu, -⟩, -⟩ | ⟨CV, ell, A', -, hsl, -⟩
        · have htr : Q.trace.time r = Q.params.ts l + 6 * Q.params.Δ := hu.2.2.1
          linarith
        · exact (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg r) (l : Int)).mpr
            (by exact_mod_cast (show Q.params.slot (Q.trace.time r) = l from hsl).ge)
      have := (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg c) (l : Int)).mp
        (hsl.trans hrc')
      change ((l : Nat) : Int) ≤ (Q.params.slot (Q.trace.time c) : Int) at this
      omega
    refine final_source_compatible_of_votes Q hx (hrc'.trans hcd) (hcut l hl) hsrc
      fun z q e hqr hz hv hes => ?_
    rcases Nat.lt_or_ge l (m + 1) with hlm | hlm
    · exact hprev l hl (by omega) z q e hz hv ((hm hqr).trans (hrc'.trans hcT)) hes
    · exact hcur z q e (lt_of_le_of_lt hqr hrc) hz hv (by omega)
  refine ⟨source, fun z r l O' ho hrc => ?_, fun _ C l x w O' OV hw hx hC hwr hCO hl => ?_⟩
  · have hrd : Q.trace.time r ≤ Q.deadline := (hm hrc.le).trans hcd
    have hx : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) :=
      hrun.antitone (le_max_right _ _) ho.1
    obtain ⟨-, D, CV, -, hfl, hOD⟩ := Generic.selected_highOrigin_raw_head_at G src hrun ho hrd
    rcases Nat.lt_or_ge u l with hul | hlu
    · exact Compose.Growing.compatible_of_anc_left hU hOD
        (source z r l D hrc hx hul (final_lock_same_slot_source Q hx (Or.inl ⟨CV, hfl⟩)))
    · exact Or.inl (final_high_origin_below_unanimous Q hcover hP hun hgu hub ho hlu hrd)
  · rcases Nat.lt_or_ge u l with hul | hlu
    · refine Compose.Growing.compatible_of_anc_left hU hCO (source x w l O' hw hx hul ?_)
      rcases hwr with hres | hop
      · exact Or.inl ⟨O', OV, hres, .refl⟩
      · exact Or.inr ⟨OV, hop⟩
    · exact Or.inl (final_healed_below_unanimous Q hcover hreset had hP hun hgu hub
        (hC.mono ((hm hw.le).trans hcd)) (by omega))


set_option backward.isDefEq.respectTransparency false in
/-- A low finalized cache of a bounded honest cut is below the head of a unanimous post-drain
slot: it is below the reset seed, a high origin of a label at most `u`. -/
private theorem final_renewal_low (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} {P : Blk Q.params} (hP : P ∈ Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ Q.deadline →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts (u + 1 : Nat))
    (hub : Q.params.ts u + Q.params.Δ ≤ Q.deadline)
    {z : Fin (Fintype.card V)} {c : Nat}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time c))
    (hcd : Q.trace.time c ≤ Q.deadline)
    (hlow : (Q.trace.state z c).fg.hj ≤ Healing.Growing.HZ Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst) :
    Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) (Q.trace.state z c).fg.F P := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hbh := Q.deadline_bounded
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have G : Generic.HeldStoreGeometry Q.deadline Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.deadline
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have srcAll := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  have pairing := Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn Q.trace
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
  obtain ⟨-, hz0, hzd, c₀, hsnap⟩ := final_cutZ_snapshot Q
  have ha0 : 0 ≤ a := by
    obtain ⟨⟨_, i, _, _, _, _, hi⟩, _⟩ := hreset
    exact hi ▸ hrun.time_nonneg i
  have hsa : Q.params.slot a < u := by
    have hR' := hR
    rw [Healing.drainTime_eq] at hR'
    have := (AC.ts_le_iff Q.params).mp hR'
    push_cast at this
    have := Q.params.two_le_k
    omega
  have hats : a < Q.params.ts (Q.params.slot a + 1 : Nat) := lt_of_not_ge fun h => by
    have := (AC.ts_le_iff_le_slot Q.params ha0 _).mp h
    push_cast at this
    omega
  have had : a ≤ Q.deadline := by
    have := (AC.ts_le_iff Q.params).mpr (show ((Q.params.slot a + 1 : Nat) : Int) ≤ u by omega)
    linarith [Q.params.toParams.hΔ]
  obtain ⟨x₀, r₀, m₀, S₀, hS, hr₀a, hm₀⟩ := Generic.selected_reset_seed_of_geometry G src
    pairing hrun hac.localRun hac.vstart hz0 hzd hsnap hreset had
    (final_reset_quarantine Q hcover ha0 had)
  have hr₀b := hr₀a.trans had
  exact (Generic.selected_low_finalized_below_origin_geometry Gall srcAll hrun
    (nativeChainAccountabilityFacts S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
      Q.observationBudget _) (hrun.time_nonneg c) (hcd.trans hbh)
      (fun _ hq => hrun.time_mono hq.le) hz hlow hS (hr₀b.trans hbh)).trans
    (final_high_origin_below_unanimous Q hcover hP hun hgu hub hS
      (by have : m₀ ≤ Q.params.slot a := hm₀; omega) hr₀b)

set_option backward.isDefEq.respectTransparency false in
/-- **A later cast has `P` at or below its finality, or above it and viable**, unless a strictly
higher report extends `P` by the horizon: at an honest slot-`(m + 1)` cast by `T`, `m ≥ u + 1`,
when the honest votes of the slots `u + 1 … m` by `T` and the earlier slot-`(m + 1)` votes extend
the unanimous post-drain head `P`. Finality compares with `P` by the earlier writes; a held `P`
is viable or a higher report exists; the caster accepted `P` before the freeze. -/
theorem final_renewal_cast_viable_or_escape (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} {P : Blk Q.params} (hP : P ∈ Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
    (hslot : P.slot = u) (hu : 0 < u)
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ Q.deadline →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts (u + 1 : Nat))
    (hTb : Q.params.ts u + 6 * Q.params.Δ ≤ Q.deadline)
    {m : Nat} (hum : u + 1 ≤ m) {T : Time} (hTd : T ≤ Q.deadline)
    (hprev : ∀ s, u + 1 ≤ s → s ≤ m → ∀ x q e, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time q) →
      AC.VoteAt Q.trace.projAC x q e → Q.trace.time q ≤ T → e.msg.slot = s →
      AC.VoteExtends (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg P)
    {y : Fin (Fintype.card V)} {j : Nat} {ell : ACLabel (goldilocksNode Q.params)}
    {e : AC.Em Q.params (List (FG.Att (Fintype.card V)))}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    (hc : AC.CastAt Q.trace.projAC y j ell e) (hs : e.msg.slot = m + 1)
    (hjT : Q.trace.time j ≤ T)
    (hearlier : ∀ x q e', q < j → Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time q) →
      AC.VoteAt Q.trace.projAC x q e' → e'.msg.slot = m + 1 →
      AC.VoteExtends (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e'.msg P) :
    Healing.Growing.HigherReportBy Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst P T ∨
      Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) P ell.frame.F ∨
        (Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) ell.frame.F P ∧
          AC.ViableAtVote ell e (m + 1) P) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hjd : Q.trace.time j ≤ Q.deadline := hjT.trans hTd
  obtain ⟨hbh, hnet, hboot, -, -, -, hnr, -⟩ := final_native_regime Q hjd
  have hrj := (hac.upTo (hrun.time_nonneg j)).localRun
  have hcj := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hsj : e.msg.slot = Q.params.slot (Q.trace.time j) := (AC.castAt_specU hrj.toU hy hcj).2.1
  have hjs : Q.params.ts (m + 1 : Nat) ≤ Q.trace.time j :=
    (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg j) _).mpr (by rw [← hs, hsj])
  have hum' := (AC.ts_le_iff Q.params).mpr (show ((u + 1 : Nat) : Int) ≤ m by omega)
  have hsucc := AC.ts_succ u (sp := Q.params)
  have hsucc' := AC.ts_succ m (sp := Q.params)
  have hub : Q.params.ts u + Q.params.Δ ≤ Q.deadline := by linarith
  have hfr : ell.frame = Node.frame (Q.trace.state y j) :=
    Simulation.projectedTrace_call_frame S policy Q.run.2 Q.hn (Compose.projAC_callAt.mp hc.1)
  have hFeq : ell.frame.F = (Q.trace.state y j).fg.F := congrArg Frame.F hfr
  obtain ⟨-, hO1, hO2⟩ := final_renewal_compare Q hreset hcover hP hun hgu hR hub hTd hprev hjT
    (by omega) hearlier
  rcases final_finalized_compatible_before Q hcover hy hjd hO1 hO2
      (final_renewal_low Q hreset hcover hP hun hgu hR hub hy hjd) with hFP | hPF
  swap
  · exact Or.inr (Or.inl (hFeq ▸ hPF))
  -- viability of a held `P`, or a higher report
  have hviable : P ∈ (Q.trace.state y j).fg.tree → (Q.trace.state y j).fg.IsViable P ∨
      Healing.Growing.HigherReportBy Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst P T := by
    intro hPt
    rcases final_held_viable_or_higher_report Q hcover hy hjd hO1 hO2
        (final_high_above_unanimous Q hreset hcover hP hun hgu hR hTb hy hjd hPt .refl) hPt with
      h | ⟨z, r, e', C, hz, hrj', hto, -, hPC, hlt⟩
    · exact Or.inl h
    · exact Or.inr (Healing.Growing.higherReportBy_iff.2
        ⟨z, r, e', C, hz, hto, (hrun.time_mono hrj'.le).trans hjT, hPC, hlt⟩)
  by_cases hesc : Healing.Growing.HigherReportBy Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst P T
  · exact Or.inl hesc
  have hs' := Simulation.nativeACTrace_syncACAt S policy Q.run.2 Q.hn Q.valid Q.noCollision hnet
  rw [← projectedTrace_projAC] at hs'
  have hsync : SyncACAt (goldilocksNode Q.params)
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
      Q.gst (Q.params.ts u + 2 * Q.params.Δ) Q.trace.projAC := by
    have hlim : Q.params.ts u + 2 * Q.params.Δ ≤ Q.run.2.horizon := by linarith
    constructor
    · intro x i v hx hi hgi hit y j ell hy hj hdl
      exact hs'.1 x i v hx hi hgi (hit.trans hlim) y j ell hy hj hdl
    · intro x i B hx hi hgi hit y j ell hy hj hdl hF
      exact hs'.2 x i B hx hi hgi (hit.trans hlim) y j ell hy hj hdl hF
  obtain ⟨w, q, e', hw, hv, hes, hqt⟩ := final_honest_slot_vote Q hgu hub
  have h := Healing.Growing.unanimous_later_vote_viable_core_atWith hac hsync
    (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
      Simulation.projectedTrace_historical_ac_catch S policy Q.run.2 Q.hn Q.valid
        Q.noCollision hnet hboot hw ha ht hy hc hi hanc)
    (fun _ _ _ _ hc => Simulation.projectedTrace_call_frame S policy Q.run.2 Q.hn
      (Compose.projAC_callAt.mp hc))
    hP hslot hu hun (by linarith) (by omega : u ≤ m) hy hc hs hjd
    (fun r hrk hr => hnr y r (hrun.antitone (hrun.time_mono hrk) hy)
      (Compose.projAC_restartAt.mpr hr) (hrun.time_mono hrk))
    ⟨w, q, e', hw, hv, hes, hqt⟩ hFP fun hPt => (hviable hPt).resolve_right hesc
  exact Or.inr (Or.inr ⟨h.1, Or.inl h.2⟩)

set_option backward.isDefEq.respectTransparency false in
/-- **Every later honest vote by a horizon extends the unanimous head, or a higher report
exists.** After a unanimous post-drain slot `u` with head `P`, every honest vote of every slot
`r ∈ [u + 1, N]` cast by `T ≤ Q.deadline` extends `P`, unless a node honest at its report and at
`c_z` reports a strictly higher descendant of `P` by `T`. The slot-`(u + 1)` votes by
`final_post_drain_next_votes_extend`; each later slot by `extend_next_votes_core_atWith`, with
the casts by `final_renewal_cast_viable_or_escape`. -/
theorem final_renewal_votes_extend (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} {P : Blk Q.params} (hP : P ∈ Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
    (hslot : P.slot = u) (hu : 0 < u)
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ Q.deadline →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts (u + 1 : Nat))
    (hTb : Q.params.ts u + 6 * Q.params.Δ ≤ Q.deadline)
    {T : Time} (hTd : T ≤ Q.deadline) (N : Nat) :
    Healing.Growing.HigherReportBy Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst P T ∨
      ∀ r, u + 1 ≤ r → r ≤ N → ∀ x q e, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time q) →
        AC.VoteAt Q.trace.projAC x q e → Q.trace.time q ≤ T → e.msg.slot = r →
        AC.VoteExtends (Q.trace.HonestBlocksAt
            (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg P := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨hbh, hnet, hboot, hawake, hf, hcs, hnr, -⟩ := final_native_regime Q hTd
  have hsucc := AC.ts_succ u (sp := Q.params)
  -- a vote of slot `s` is cast from `t_s` on
  have hstart : ∀ x q e, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time q) →
      AC.VoteAt Q.trace.projAC x q e → Q.params.ts e.msg.slot ≤ Q.trace.time q := by
    rintro x q e hx ⟨ell, hc⟩
    have hrq := (hac.upTo (hrun.time_nonneg q)).localRun
    have hsq : e.msg.slot = Q.params.slot (Q.trace.time q) :=
      (AC.castAt_specU hrq.toU hx (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1
    exact (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg q) _).mpr (by rw [hsq])
  have ha0 : 0 ≤ a := by
    obtain ⟨⟨_, i, _, _, _, _, hi⟩, _⟩ := hreset
    exact hi ▸ hrun.time_nonneg i
  have hau : a < Q.params.ts (u + 1 : Nat) :=
    (Healing.lt_drainTime (sp := Q.params) ha0).trans_le hR
  have has : Q.params.slot a < u + 1 := by
    have := (AC.ts_le_iff_le_slot Q.params ha0 ((u + 1 : Nat) : Int)).not.mp (not_le.mpr hau)
    push_cast at this
    omega
  refine Healing.Growing.extend_slots_or_escape (fun _ x q e hx hv hqT hes => ?_)
    fun hesc m hum _ hprev => ?_
  · exact final_post_drain_next_votes_extend Q (max_le hTd (by linarith)) hP hslot hgu
      (le_max_right _ _) (fun y j e hy hv hj hs => hun y j e hy hv (hj.trans (max_le hTd
        (by linarith))) hs) hreset hcover has x q e hx hv (hqT.trans (le_max_left _ _)) hes
  -- the slot `m + 1`: vacuous before `t_{m+1}`
  intro x q e hx hv hqT hes
  have hm1 := hstart x q e hx hv
  rw [hes] at hm1
  have hmT : Q.params.ts (m + 1 : Nat) ≤ T := hm1.trans hqT
  have hsm := AC.ts_succ m (sp := Q.params)
  have hum' := (AC.ts_le_iff Q.params).mpr (show (u : Int) ≤ m by omega)
  have hg : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts m := hgu.trans hum'
  have hcount : ∀ c, Q.params.ts m + Q.params.Δ ≤ Q.trace.time c → Q.trace.time c ≤ T →
      ∀ x ∈ (voteK S policy Q.run.2).committee m ∩
        {x | Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time c)},
      ∃ j e, AC.VoteAt Q.trace.projAC x j e ∧ e.msg.slot = m ∧
        Q.trace.time j ≤ Q.params.ts m + Q.params.Δ :=
    fun c h1 h2 => Simulation.projectedTrace_warm_vote_batch S policy Q.run.2 Q.hn Q.valid
      Q.noCollision hnet hbh hboot hawake hf hcs hnr hg h1 h2
  let t := Q.params.ts m + Q.params.Δ
  have htT : t ≤ T := by simp only [t]; linarith
  have htick : ∀ x, Q.run.2.key x ∉ Q.run.2.faultyAt t → ∃ c, Q.trace.time c = t := by
    intro x hx
    have hpub : Q.params.toParams.IsPublic t := by
      refine ⟨4 * (m : Int) + 1, ?_⟩
      simp only [t, AC.ACParams.ts]
      ring
    have haw := hawake x t hx (by simp only [t]; linarith) htT
    have hwn : (Simulation.nativeACTrace S policy Q.run.2 Q.hn).awake x t := by
      rw [Simulation.nativeACTrace_awake_iff]
      exact (projectedTrace_awake S policy Q.run.2 Q.hn x t).mp haw
    obtain ⟨c, _, _, _, hct⟩ := Simulation.nativeACTrace_tick_of_awake S policy Q.run.2 Q.hn
      Q.valid hx hpub hwn
    exact ⟨c, by simpa only [Simulation.nativeACTrace_time_eq, projectedTrace_time] using hct⟩
  have hvotes : ∀ x, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.params.ts (m + 1 : Nat)) →
      x ∈ (voteK S policy Q.run.2).committee m → ∃ q e,
      AC.VoteAt Q.trace.projAC x q e ∧ e.msg.slot = m ∧
        Q.trace.time q ≤ Q.params.ts m + Q.params.Δ := by
    intro x hx hxK
    have hxt : Q.run.2.key x ∉ Q.run.2.faultyAt t :=
      fun hfa => hx (Q.run.2.faultyAt_mono (by simp only [t]; linarith) hfa)
    obtain ⟨c, hct⟩ := htick x hxt
    exact hcount c hct.ge (hct ▸ htT) x ⟨hxK, hct ▸ hxt⟩
  have hslotge : ∀ i, Q.params.ts (m + 1 : Nat) ≤ Q.trace.time i →
      (m : Int) ≤ (Q.params.slot (Q.trace.time i) : Int) - 1 := by
    intro i hi
    have := (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg i) ((m + 1 : Nat) : Int)).mp hi
    change ((m + 1 : Nat) : Int) ≤ (Q.params.slot (Q.trace.time i) : Int) at this
    push_cast at this
    omega
  have hs' := Simulation.nativeACTrace_syncACAt S policy Q.run.2 Q.hn Q.valid Q.noCollision hnet
  rw [← projectedTrace_projAC] at hs'
  have hsync : SyncACAt (goldilocksNode Q.params)
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
      Q.gst (Q.params.ts m + 2 * Q.params.Δ) Q.trace.projAC := by
    have hlim : Q.params.ts m + 2 * Q.params.Δ ≤ Q.run.2.horizon := by linarith
    constructor
    · intro x i v hx hi hgi hit y j ell hy hj hdl
      exact hs'.1 x i v hx hi hgi (hit.trans hlim) y j ell hy hj hdl
    · intro x i B hx hi hgi hit y j ell hy hj hdl hF
      exact hs'.2 x i B hx hi hgi (hit.trans hlim) y j ell hy hj hdl hF
  refine Healing.Growing.extend_next_votes_core_atWith (b := T) hac hsync
    (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
      Simulation.projectedTrace_historical_ac_catch S policy Q.run.2 Q.hn Q.valid
        Q.noCollision hnet hboot hw ha ht hy hc hi hanc)
    (hprev m hum le_rfl) (by linarith)
    (Simulation.projectedTrace_committeePAt S policy Q.run.2 Q.hn Q.valid Q.noCollision)
    (Simulation.projectedTrace_committeeT S policy Q.run.2 Q.hn Q.valid Q.noCollision)
    (voteK_ncard S policy Q.run.2 Q.hn Q.valid) hvotes
    (fun i hi hib => Simulation.projectedTrace_warm_faultBoundK S policy Q.run.2 Q.hn Q.valid
      Q.noCollision hawake hnr hib
      (hg.trans' (by linarith) |>.trans ((AC.ts_le_iff Q.params).mpr (hslotge i hi)))
      (by linarith)
      (hcs _ (hrun.time_nonneg i) hib m (by linarith) (by linarith)))
    (fun i hi hib => hcs _ (hrun.time_nonneg i) hib (m + 1) (by linarith) hi)
    (fun y j ell e hy hc hs hjT hearlier => ?_) x q e hx hv hqT hes
  rcases final_renewal_cast_viable_or_escape Q hreset hcover hP hslot hu hun hgu hR hTb hum hTd
      hprev hy hc hs hjT hearlier with h | h
  · exact absurd h hesc
  · exact h

set_option backward.isDefEq.respectTransparency false in
/-- **A later honest update is fast above the unanimous head, or a higher report exists.** After
a unanimous post-drain slot `u` with head `P`, an honest update of a slot `r > u` by
`T ≤ Q.deadline` writes a fast lock on a block above `P`, unless a node honest at its report and
at `c_z` reports a strictly higher descendant of `P` by `T`. The honest votes of slots `r` and
`r + 1` by `T` extend `P` (`final_renewal_votes_extend`); the update's finality is below `P`; every
live lock compares with `P` by its source. -/
theorem final_renewal_fast_supply (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} {P : Blk Q.params} (hP : P ∈ Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
    (hslot : P.slot = u) (hu : 0 < u)
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ Q.deadline →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts (u + 1 : Nat))
    (hTb : Q.params.ts u + 6 * Q.params.Δ ≤ Q.deadline)
    {T : Time} (hTd : T ≤ Q.deadline)
    {y : Fin (Fintype.card V)} {j r : Nat} {ell : ACLabel (goldilocksNode Q.params)}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j)) (hur : u < r)
    (hup : AC.UpdateAt Q.trace.projAC y j r ell) (hjT : Q.trace.time j ≤ T) :
    Healing.Growing.HigherReportBy Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst P T ∨
      ∃ D CV, AC.FastUpdateAt Q.trace.projAC y j r D CV ∧ Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) P D := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  have hbh := Q.deadline_bounded
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hm := hrun.time_mono
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac.localRun.coherent
  by_cases hesc : Healing.Growing.HigherReportBy Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst P T
  · exact Or.inl hesc
  refine Or.inr ?_
  have hvotes := (final_renewal_votes_extend Q hreset hcover hP hslot hu hun hgu hR hTb hTd
    (r + 1)).resolve_left hesc
  have htj : Q.trace.time j = Q.params.ts r + 6 * Q.params.Δ := hup.2.2.1
  have hjd : Q.trace.time j ≤ Q.deadline := hjT.trans hTd
  have hj0 := hrun.time_nonneg j
  have hsucc := AC.ts_succ u (sp := Q.params)
  have hsr := AC.ts_succ r (sp := Q.params)
  have hsr1 := AC.ts_succ (r + 1) (sp := Q.params)
  have hur' := (AC.ts_le_iff Q.params).mpr (show ((u + 1 : Nat) : Int) ≤ r by omega)
  have hub : Q.params.ts u + Q.params.Δ ≤ Q.deadline := by linarith
  have hslotj : Q.params.slot (Q.trace.time j) = r + 1 := by
    rw [htj]
    apply AC.slot_of_mem <;> linarith
  obtain ⟨source, hO1, hO2⟩ := final_renewal_compare Q hreset hcover hP hun hgu hR hub hTd
    (m := r) (fun s h1 h2 => hvotes s h1 (by omega)) hjT (by omega)
    (fun x q e hq hx hv hs => hvotes (r + 1) (by omega) le_rfl x q e hx hv
      ((hm hq.le).trans hjT) hs)
  have hcomp := final_finalized_compatible_before Q hcover hy hjd hO1 hO2
    (final_renewal_low Q hreset hcover hP hun hgu hR hub hy hjd)
  have hFP : Anc (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) (Q.trace.state y j).fg.F P := by
    rcases final_finality_below_or_higher_report_of_compatible Q hy hjd hcomp with
      h | ⟨z, r', e, C, hz, hrj, hto, -, hPC, hlt⟩
    · exact h
    · exact absurd (Healing.Growing.higherReportBy_iff.2
        ⟨z, r', e, C, hz, hto, (hm hrj.le).trans hjT, hPC, hlt⟩) hesc
  have hfr : ell.frame = Node.frame (Q.trace.state y j) :=
    Simulation.projectedTrace_call_frame S policy Q.run.2 Q.hn (Compose.projAC_callAt.mp hup.1)
  have hFB : Anc (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) ell.frame.F P := by
    rw [congrArg Frame.F hfr]
    exact hFP
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have hBg : P.root ≠ Q.params.genesisRoot := by
    intro hg
    have hgen := (Gall.genesis y j _ hj0 (hjd.trans hbh) (fun _ hq => hm hq.le) hy).1
    have heq := hU.1 hP ⟨y, j, _, hj0, fun _ hq => hm hq.le, hy, hgen⟩ hg
    have hs0 := congrArg (fun b => b.slot) heq
    simp [Params.genesisBlock] at hs0
    omega
  obtain ⟨C, hconf, hPC, D, hfast, hPD⟩ := final_renewal_selection Q hy hup hjd
    (hgu.trans (by linarith)) hBg hFB
    (fun x q e hx hv hq hs => hvotes r (by omega) (by omega) x q e hx hv (hq.trans hjT) hs)
  have ha0 : 0 ≤ a := by
    obtain ⟨⟨_, i, _, _, _, _, hi⟩, _⟩ := hreset
    exact hi ▸ hrun.time_nonneg i
  have had : a ≤ Q.deadline := by
    have := Healing.lt_drainTime (sp := Q.params) ha0
    linarith
  have hlocks := Healing.Growing.ResetPremisesUpTo.call_locks_compatible_of_sources_atWith hac
    hy hup.1 (hR.trans (by linarith)) htj.le
    (fun r' hrj s D' hyr horig hs hsr' => by
      rcases Nat.lt_or_ge u s with hus | hsu
      · exact source y r' s D' hrj hyr hus (final_lock_same_slot_source Q hyr horig)
      · exact Or.inl (final_healed_below_unanimous Q hcover hreset had hP hun hgu hub
          (Compose.Growing.HealedOrigin.of_lock hs
            (Compose.Growing.lockWithin_iff.2 ⟨y, r', hyr, (hm hrj.le).trans hjd, horig⟩))
          (by omega)))
    fun r' hrj B CV hop => source y r' (r + 1) B hrj (hrun.antitone (hm hrj.le) hy)
      (by omega) (Or.inr ⟨CV, hop⟩)
  have hrj := hac.upTo hj0
  have hPhi := AC.frameIn_of_callAt hrj.localRun hy ((Trace.upTo_callAt _).mpr ⟨le_rfl, hup.1⟩)
  have hPt := AC.frame_mem_of_between Q.params hU hPhi.1 hPhi.2
    (AC.deepest_mem hfast).1.1.1 hPD hFB
  exact final_renewal_fast_update_unvetoed Q hy hup hconf hfast hFB hBg hPC hPD
    (Healing.Growing.not_conflictsWithLock_of_compatible_core_at hrj subset_rfl hU hy hup.1 hPt
      hlocks)

set_option backward.isDefEq.respectTransparency false in
/-- **The escape is a held strictly higher report.** A higher report above `B` by
`T ≤ Q.deadline` is, for every `c ≥ T`, a report by `c` of a node honest at `max(c_z, t_r)`,
held in its store, above `B` and strictly higher than `B` there: the second disjunct of
`final_report_row_by_sign_gap` and `final_report_cover_by_sign_gap`. -/
theorem final_higher_report_of_escape (Q : HealthyQueryAt S A V cfg M cap) {B : Blk Q.params}
    {T c : Time} (hTd : T ≤ Q.deadline) (hTc : T ≤ c)
    (h : Healing.Growing.HigherReportBy Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst B T) :
    ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
      Q.run.2.key z ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
      R ∈ (Q.trace.state z r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R ∧
      ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hR := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have hrun := hR.toLocalRun
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have srcAll := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  obtain ⟨z, r, e, R, hz, hto, hrT, hBR, hlt⟩ := Healing.Growing.higherReportBy_iff.1 h
  have hzr : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) :=
    hrun.antitone (le_max_right _ _) hz
  have hrep := (Generic.reportAt_iff_toFGAtWith hR hzr).mpr ⟨e, hto⟩
  exact ⟨z, r, R, hrep, hrT.trans hTc, hz,
    Generic.selected_report_held_of_geometry Gall srcAll (hrun.time_nonneg r)
      ((hrT.trans hTd).trans Q.deadline_bounded) (fun _ hq => hrun.time_mono hq.le) hzr hrep,
    hBR, hlt⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The renewal inputs after a unanimous slot, or a higher report.** After a unanimous
post-drain slot `u` with head `P`, by a horizon `T ≤ Q.deadline`: every update of a slot
`r > u` of a node honest at it is fast on a block above `P`, and every honest vote of a slot
`r + 1`, `r > u`, extends `P`, unless a node honest at its report and at `c_z` reports a strictly
higher descendant of `P` by `T` (`final_higher_report_of_escape` turns that into a held higher
report). These are the `r > u` cases of `hsupply` and `hext` of
`final_report_row_by_sign_gap`. -/
theorem final_renewal_inputs (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} {P : Blk Q.params} (hP : P ∈ Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
    (hslot : P.slot = u) (hu : 0 < u)
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ Q.deadline →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts (u + 1 : Nat))
    (hTb : Q.params.ts u + 6 * Q.params.Δ ≤ Q.deadline)
    {T : Time} (hTd : T ≤ Q.deadline) :
    Healing.Growing.HigherReportBy Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst P T ∨
      ((∀ y r j lr, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) → u < r →
        Q.trace.time j ≤ T → AC.UpdateAt Q.trace.projAC y j r lr →
        ∃ D CV, AC.FastUpdateAt Q.trace.projAC y j r D CV ∧ Anc (Q.trace.HonestBlocksAt
            (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) P D) ∧
      (∀ r, u < r → ∀ x q e, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time q) →
        AC.VoteAt Q.trace.projAC x q e → Q.trace.time q ≤ T → e.msg.slot = r + 1 →
        AC.VoteExtends (Q.trace.HonestBlocksAt
            (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) e.msg P)) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  by_cases hesc : Healing.Growing.HigherReportBy Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst P T
  · exact Or.inl hesc
  refine Or.inr ⟨fun y r j lr hy hur hjT hup => ?_, fun r hur x q e hx hv hqT hes => ?_⟩
  · exact (final_renewal_fast_supply Q hreset hcover hP hslot hu hun hgu hR hTb hTd hy hur hup
      hjT).resolve_left hesc
  · have hrq := (hac.upTo (hrun.time_nonneg q)).localRun
    obtain ⟨ell, hc⟩ := hv
    have hsq : e.msg.slot = Q.params.slot (Q.trace.time q) :=
      (AC.castAt_specU hrq.toU hx (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1
    exact (final_renewal_votes_extend Q hreset hcover hP hslot hu hun hgu hR hTb hTd
      (Q.params.slot (Q.trace.time q))).resolve_left hesc (r + 1) (by omega) (by omega) x q e hx
      ⟨ell, hc⟩ hqT hes

set_option backward.isDefEq.respectTransparency false in
/-- **The writes by a horizon compare with a unanimous post-drain head, or a higher report
exists.** After a unanimous post-drain slot `u` with head `P`, every high origin written by
`T ≤ Q.deadline` and, under the cover, every healed origin written by `T` compares with `P`,
unless a node honest at its report and at `c_z` reports a strictly higher descendant of `P` by
`T`. Labels up to `u` are below `P`; a later write has an honest supporting vote of its label at
or before it, and those votes extend `P` (`final_renewal_votes_extend`). -/
theorem final_post_drain_origins_compatible (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} {P : Blk Q.params} (hP : P ∈ Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
    (hslot : P.slot = u) (hu : 0 < u)
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ Q.deadline →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts (u + 1 : Nat))
    (hTb : Q.params.ts u + 6 * Q.params.Δ ≤ Q.deadline)
    {T : Time} (hTd : T ≤ Q.deadline) :
    Healing.Growing.HigherReportBy Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst P T ∨
      ((∀ z r l O', Healing.Growing.HighOrigin Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
        Q.trace.time r ≤ T → Compatible (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' P) ∧
      (Healing.Growing.HighSourceCover Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
        Compose.Growing.HealedOrigin Q.trace
            (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst
          (Healing.Growing.healedLockFloor Q.params a)
          (Healing.Growing.healedOriginFloor Q.params a) C s T → Compatible (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) C P)) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hm := hrun.time_mono
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac.localRun.coherent
  have G : Generic.HeldStoreGeometry Q.deadline Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.deadline
  by_cases hesc : Healing.Growing.HigherReportBy Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst P T
  · exact Or.inl hesc
  refine Or.inr ?_
  have hsucc := AC.ts_succ u (sp := Q.params)
  have hub : Q.params.ts u + Q.params.Δ ≤ Q.deadline := by linarith
  have hvotes := (final_renewal_votes_extend Q hreset hcover hP hslot hu hun hgu hR hTb hTd
    (Q.params.slot T)).resolve_left hesc
  obtain ⟨had, hcut⟩ := final_label_cutZ Q hreset hcover hR hub
  -- a result or optimistic write of a label after `u`, by `T`, compares with `P`
  have source : ∀ (x : Fin (Fintype.card V)) r l (D : Blk Q.params), Q.trace.time r ≤ T →
      Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r) → u + 1 ≤ l →
      ((∃ C CV, AC.ResultAt Q.trace.projAC x r l C CV ∧ Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) D C) ∨
        ∃ CV, AC.OptimisticLockAt Q.trace.projAC x r l D CV) → Compatible (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) D P := by
    intro x r l D hrT hx hl hsrc
    have hT0 : 0 ≤ T := (hrun.time_nonneg r).trans hrT
    have hlT : l ≤ Q.params.slot T := by
      have hsl : Q.params.ts l ≤ Q.trace.time r := by
        rcases hsrc with ⟨C, CV, ⟨ell, hu', -⟩, -⟩ | ⟨CV, ell, A', -, hsl, -⟩
        · have htr : Q.trace.time r = Q.params.ts l + 6 * Q.params.Δ := hu'.2.2.1
          linarith
        · exact (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg r) (l : Int)).mpr
            (by exact_mod_cast (show Q.params.slot (Q.trace.time r) = l from hsl).ge)
      have := (AC.ts_le_iff_le_slot Q.params hT0 (l : Int)).mp (hsl.trans hrT)
      change ((l : Nat) : Int) ≤ (Q.params.slot T : Int) at this
      omega
    exact final_source_compatible_of_votes Q hx (hrT.trans hTd) (hcut l hl) hsrc
      fun z q e hqr hz hv hes => hvotes l hl hlT z q e hz hv ((hm hqr).trans hrT) hes
  have hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ T → Compatible (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) O' P := by
    intro z r l O' ho hrT
    have hrd : Q.trace.time r ≤ Q.deadline := hrT.trans hTd
    have hx : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) :=
      hrun.antitone (le_max_right _ _) ho.1
    obtain ⟨-, D, CV, -, hfl, hOD⟩ := Generic.selected_highOrigin_raw_head_at G src hrun ho hrd
    rcases Nat.lt_or_ge u l with hul | hlu
    · exact Compose.Growing.compatible_of_anc_left hU hOD
        (source z r l D hrT hx hul (final_lock_same_slot_source Q hx (Or.inl ⟨CV, hfl⟩)))
    · exact Or.inl (final_high_origin_below_unanimous Q hcover hP hun hgu hub ho hlu hrd)
  refine ⟨hO1, fun _ C s hC => ?_⟩
  rcases Nat.lt_or_ge u s with hsu | hsu
  · rcases Compose.Growing.healedOrigin_iff.1 hC with ⟨-, horig⟩ | ⟨-, hlock⟩ | ⟨x, i, hib, ho⟩
    · obtain ⟨x, i, CV, hx, hib, hres | hop⟩ := Compose.Growing.originWithin_iff.1 horig
      · exact source x i s C hib hx hsu (Or.inl ⟨C, CV, hres, .refl⟩)
      · exact source x i s C hib hx hsu (Or.inr ⟨CV, hop⟩)
    · obtain ⟨x, i, hx, hib, hl⟩ := Compose.Growing.lockWithin_iff.1 hlock
      exact source x i s C hib hx hsu (final_lock_same_slot_source Q hx hl)
    · exact hO1 x i s C ho hib
  · exact Or.inl (final_healed_below_unanimous Q hcover hreset had hP hun hgu hub
      (hC.mono hTd) (by omega))

end Consensus.Goldilocks.Dynasty.FinalProgress
end
